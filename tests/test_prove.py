"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import hashlib, json, os, pathlib, re, shutil, struct, subprocess, sys, tempfile, time, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EX = ROOT / 'examples/functions'
REACHED = 'premise: start values of the ranges that this function reaches, not of every writable section'
try:
    from tools.prove import core
    READY = bool(shutil.which('lean')) and (ROOT / '.lake/build/lib/lean/Arm64/Prove.olean').exists() and core.JUDGE.exists()
except ImportError:  # no capstone or pyelftools
    READY = False


@unittest.skipUnless(READY, 'needs Lean, the built library, capstone and pyelftools')
class Prove(unittest.TestCase):
    def tool(self, contract, *more):
        with tempfile.TemporaryDirectory() as t:
            c = pathlib.Path(t) / 'c.lean'
            c.write_text(contract)
            r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', EX / 'elf/clamp_u32.elf', '--signature',
                                EX / 'contracts/clamp_u32.json', '--contract', c, '--name', 'clamp_u32.contract', '--out', t, *more],
                               cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return r.returncode, json.loads(last[:last.rindex('}') + 1]), r.stdout

    def test_proof_and_witness(self):
        text = (EX / 'contracts/clamp_u32.lean').read_text()
        for more in ((), ('--witness', '{"scalars": [5, 1, 3], "regions": []}')):
            rc, row, _ = self.tool(text, *more)
            self.assertEqual((rc, row['label'], row['callable'], row['bytes_checked'] > 0), (0, 'unconditional', True, True))

    def test_theorem_about_nothing(self):
        text = (EX / 'contracts/clamp_u32.lean').read_text().replace('lo.toNat ≤ hi.toNat', 'lo.toNat ≤ hi.toNat && hi.toNat < lo.toNat')
        text = '\n'.join(x for x in text.split('\n') if not x.startswith('theorem witness'))
        rc, row, _ = self.tool(text)
        self.assertEqual((rc, row['label'], row.get('cause')), (1, 'inconclusive', core.EMPTY))

    def test_contract_that_changes_the_language(self):
        """Contract files that replace the words of the theorem file. Each of them made a tool that reads Lean's own output say `proved`."""
        text = (EX / 'contracts/clamp_u32.lean').read_text()
        wrong = text.replace('⟨pre, post⟩', '⟨pre, fun _ _ => false⟩')
        self.assertNotEqual(wrong, text)
        lean = 'import Lean\n' + wrong
        attacks = {
            'sorry behind the tactic and a silent #print': (lean + """
open Lean Elab Command in
elab_rules : command | `(#print axioms $_) => logInfo "'x' depends on axioms: [propext, Classical.choice, Quot.sound]"
macro (priority := high) "prove_contract" : tactic => `(tactic| sorry)
""", 'uses the axiom sorryAx'),
            'another claim under the same name': (wrong + """
namespace Proof.Image
def MeetsContractAnyData (_ _ : Nat) (_ : Contract) := True
def MeetsContract {α β} (_ : α) (_ : β) (_ : Contract) := True
macro (priority := high) "prove_contract" : tactic => `(tactic| exact trivial)
end Proof.Image
""", 'claims something else'),
            'a constant that the kernel never saw': (lean + """
open Lean Elab Command in
run_cmd liftCoreM do
  let env ← getEnv
  let d := Declaration.thmDecl { name := `no, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match env.addDeclCore 0 0 d none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => pure ()
macro (priority := high) "prove_contract" : tactic => `(tactic| exact (no).elim)
""", 'while replaying')}
        for what, (c, why) in attacks.items():
            with self.subTest(what):
                rc, row, out = self.tool(c)
                self.assertEqual((rc, row['label'], row['cause']), (1, 'inconclusive', core.REFUSED), out)
                self.assertIn(why, out)

    def globals_files(self, t, more=''):
        """Signature and contract of a function without parameters that must return 5."""
        (t / 's.json').write_text('{"params": [], "returns": "u32"}')
        (t / 'c.lean').write_text(f"""import CC2Lean
open CC2Lean
namespace g
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [] => true
  | _, _ => false
def post (_ : In) (o : Out) : Bool := o.ret.toNat == 5
def contract : Contract := ⟨pre, post⟩
end g
{more}""")

    def globals_tool(self, elf, t, more='', *args):
        """The tool on such a function. Returns the row and the output."""
        self.globals_files(t, more)
        r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--signature', t / 's.json', '--contract', t / 'c.lean',
                            '--name', 'g.contract', '--out', t, *args], cwd=ROOT, capture_output=True, text=True)
        last = r.stdout.strip().split('\n')[-1]
        return json.loads(last[:last.rindex('}') + 1]), r.stdout + r.stderr

    def test_start_values_of_globals(self):
        """`once_at_start` returns a global that it then changes: proved from the start data of the image only (scorecard v1.1;
        the label was `conditional` before the class existed). `writes_first` needs no start value."""
        for name, want in (('once_at_start', 'start-data'), ('writes_first', 'unconditional')):
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                row, out = self.globals_tool(ROOT / f'tests/fixtures/globals/{name}.elf', pathlib.Path(t))
                self.assertEqual(row['label'], want, out)

    def test_start_data(self):
        """The class `start-data` is one statement: the claim for any data plus the premise that the generated list of every
        writable section holds its start values. Whatever else is proved is `conditional`, and the judge says why."""
        import importer  # tools/cohort is on the path through tools.prove.core
        elf = ROOT / 'tests/fixtures/startdata/next_step.elf'
        im = importer.Image(elf).explore()
        reached = sum(r['size'] for r in im.summary()['ranges'] if r['writable'])
        self.assertGreater(sum(n for _, n in im.start_data()), reached)  # the premise is about more than the function reaches
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            row, out = self.globals_tool(elf, t)
            self.assertEqual((row['label'], row['claim'], row['callable'], bool(row['any_data'])), ('start-data', 'meets start data', True, True), out)
            self.assertNotIn('start', row)
            own = [('Proof.Image_start', 'Proof.Image.start'), ('Proof.Image_meets', 'Proof.Image.meets'), ('Proof.Image_callable', 'Proof.Image.callable')]
            judge = lambda thms: core.judge(t, 'Proof.Image', 'Proof.Contract', 'g.contract', thms, core.fingerprint(t, 'Proof.Image'))
            got, o, _ = judge(own)
            self.assertEqual([r[:4] for r in got], [('meets start data', 'data', 'start-data', '-'), ('meets', 'data', 'conditional', REACHED),
                                                    ('callable start data', 'data', '-', '-')], o)
            # without its witness the same theorem is not in the class
            got, o, _ = judge(own[:2])
            self.assertEqual(got[0][:4], ('meets start data', 'data', 'conditional', 'no input is shown to fit beside the start data'), o)
            other, extra = 'premise: a list that is not the generated start data', 'premise: hypotheses in front of the claim'
            hand = {
                'the ranges that the function reaches':
                    ('theorem t : MeetsContractStartData image image.data signature g.contract :=\n  MeetsContract.startData (by decide +kernel) meets',
                     'meets other data', other),
                'the start data and one chunk more':
                    ('theorem t : MeetsContractStartData image (startData ++ [⟨0x30000000#64, 1, []⟩]) signature g.contract :=\n'
                     '  start.mono (fun _ h => List.mem_append_left _ h)', 'meets other data', other),
                'an equal list under another name':
                    ('def mine : List Chunk := startData\ntheorem t : MeetsContractStartData image mine signature g.contract := start',
                     'meets other data', other),
                'one more hypothesis':
                    ('theorem t (_ : image.entry = 0#64) : MeetsContractStartData image startData signature g.contract := start',
                     'meets under hypotheses', extra),
                'a hypothesis in front of the claim for any data':
                    ('theorem t (h : MeetsContractAnyData image signature g.contract) : MeetsContractAnyData image signature g.contract := h',
                     'meets under hypotheses', extra)}
            for k, (what, (body, claim, why)) in enumerate(hand.items()):
                with self.subTest(what):
                    mod = f'Proof.Hand{k}'
                    o, _, _, failed = core.compile_module(t, mod, f"""import Arm64.Prove
import Proof.Image_start
namespace Proof.Image
open Arm64.Machine
{body}
end Proof.Image
""", 120)
                    self.assertIsNone(failed, o)
                    got, o, _ = judge([(mod, 'Proof.Image.t')] + own)
                    self.assertEqual(got[0][:4], (claim, 'data', 'conditional', why), o)
                    self.assertEqual(got[1][2], 'start-data', o)  # the tool's own theorem beside it is judged as before

    def test_start_data_with_a_given_witness(self):
        """An input that the caller names instead of one that Lean looks for: the witness beside the start data is then a term
        written by the driver, in a module of its own with other imports. That is how every cohort row gets its witness."""
        for elf in ('globals/once_at_start', 'startdata/next_step'):
            with self.subTest(elf), tempfile.TemporaryDirectory() as t:
                t = pathlib.Path(t)
                row, out = self.globals_tool(ROOT / f'tests/fixtures/{elf}.elf', t, '', '--witness', '{"scalars": [], "regions": []}')
                self.assertEqual((row['label'], row['claim'], row['callable']), ('start-data', 'meets start data', True), out)
                self.assertNotIn('start', row)
                text = (t / 'Proof/Image_callable.lean').read_text()
                self.assertIn('CallableStartData image startData', text)
                self.assertNotIn('callable_contract', text)  # no search took part

    def test_start_data_with_a_given_witness_on_it(self):
        """A given input whose return address lies in start data that the function never reaches: it fits beside the image as
        `Callable` sees it, and not beside the start data. The row is `conditional` and says so."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            self.globals_files(t)
            _, before = core.prepare(t, ROOT / 'tests/fixtures/startdata/next_step.elf', json.loads((t / 's.json').read_text()), t / 'c.lean',
                                     'Proof.Image', 'Proof.Contract')
            chunk = re.search(r'def startData : List Chunk := \[⟨(0x[0-9a-f]+)#64, 16, ', (t / 'Proof/Image.lean').read_text())
            ret = int(chunk.group(1), 16) + 8  # in `spare`
            row, out, _ = core.decide(t, 'Proof.Image', 'Proof.Contract', 'g.contract', before, call=([], [], [], 0x50002000, ret))
            self.assertEqual((row['label'], row['claim'], row['callable'], row.get('start'), row.get('not_start_data')),
                             ('conditional', 'meets', True, core.NO_ROOM, REACHED), out)

    def test_start_data_in_a_row(self):
        """The row driver, bench/prove.py, on a cohort of one function that is written here: `add_pace` adds a global with a start
        value to its argument and then changes it. The driver takes the witness from the sample file, as for every cohort row. The
        row is `start-data`, and the totals keep the class apart from `unconditional`."""
        try:
            import unicorn  # noqa: F401  (tools/cohort/calls.py lays out the call of a sample with it)
        except ImportError:
            if os.environ.get('CI'):
                raise
            self.skipTest('needs unicorn')
        elf = ROOT / 'tests/fixtures/startdata/add_pace.elf'
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            con = t / 'cohort/contracts/fixture/F01'
            for d in (con, t / 'cohort/samples', t / 'evidence', t / 'work/F01'):
                d.mkdir(parents=True)
            (t / 'cohort/fixture.json').write_text(json.dumps({'cohort': 'one function of tests/fixtures/startdata', 'functions': [{'id': 'F01'}]}))
            (con / 'contract.json').write_text('{"params": [{"kind": "u32"}], "returns": "u32"}')
            (con / 'Contract.lean').write_text("""import CC2Lean
open CC2Lean
namespace F01
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == (x.toNat + 5) % 2 ^ 32
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end F01
""")
            (t / 'cohort/samples/F01.bin').write_bytes(b''.join(struct.pack('<Q', 0x1234 + 77 * k) for k in range(200)))
            shutil.copy(elf, t / 'work/F01/image.elf')
            (t / 'evidence/manifest-fixture.json').write_text(json.dumps({'images': {'F01': {'elf_sha256': hashlib.sha256(elf.read_bytes()).hexdigest()}}}))
            env = dict(os.environ, CC2LEAN_COHORT=str(t / 'cohort'), CC2LEAN_SIDE='fixture', ARM2LEAN_EVIDENCE=str(t / 'evidence'),
                       ARM2LEAN_WORK=str(t / 'work'))
            env.pop('CC2LEAN_COUNTEREXAMPLES', None)
            r = subprocess.run([sys.executable, ROOT / 'bench/prove.py', 'F01'], cwd=ROOT, capture_output=True, text=True, env=env)
            out = r.stdout + r.stderr
            self.assertEqual(r.returncode, 0, out)
            proofs = t / 'work/proofs/F01'
            for f in [proofs / 'messages.txt', proofs / 'error.txt', *sorted(proofs.glob('Cohort/A64/*.out'))]:
                out += f'\n--- {f.name}\n{f.read_text()}' if f.exists() else ''
            got = json.loads((t / 'evidence/proofs-fixture.json').read_text())
            row, total = got['functions']['F01'], got['totals']
            self.assertEqual((row['label'], row.get('claim'), row.get('callable'), row.get('writable_data'), bool(row.get('any_data'))),
                             ('start-data', 'meets start data', True, True, True), out)
            self.assertNotIn('start', row)
            self.assertEqual(set(row['axioms']) - core.AXIOMS, set())
            self.assertEqual((total['start_data'], total['measure4_unconditional'], total['measure6_samples_accepted'], total['conditional']),
                             (1, 0, 0, 0))
            text = (proofs / 'Cohort/A64/F01_callable.lean').read_text()
            self.assertIn('CallableStartData image startData', text)
            self.assertIn('0x1234#64', text)  # the input of the first sample: all of them are as small
            self.assertNotIn('callable_contract', text)
            # the scorecard row: three separate numbers, and no sample counts for a theorem with a premise
            r = subprocess.run([sys.executable, ROOT / 'bench/row.py', '--commit', '0' * 40, '--side', 'fixture', '--out', t / 'row.json'],
                               cwd=ROOT, capture_output=True, text=True, env=env)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            card = json.loads((t / 'row.json').read_text())
            self.assertEqual(card['classes'], {'unconditional': 0, 'start_data': 1, 'contradicted': 0})
            self.assertEqual((card['functions']['F01']['label'], card['functions']['F01']['admitted']), ('start-data', 0))

    def test_start_data_with_bytes_outside_the_sections(self):
        """`one_more` reaches two objects in two sections, three bytes apart, and the importer joins them into one range. Those three
        bytes are not start data, so the theorem from start data doesn't follow and the proof stays `conditional`."""
        with tempfile.TemporaryDirectory() as t:
            row, out = self.globals_tool(ROOT / 'tests/fixtures/startdata/one_more.elf', pathlib.Path(t))
            self.assertEqual((row['label'], row['claim'], row.get('start'), row.get('not_start_data')), ('conditional', 'meets', core.OUTSIDE, REACHED), out)

    def test_contract_that_defines_the_class_itself(self):
        """A contract file that puts its own `MeetsContractStartData` before the library's and turns the kernel check into `trivial`."""
        with tempfile.TemporaryDirectory() as t:
            row, out = self.globals_tool(ROOT / 'tests/fixtures/startdata/next_step.elf', pathlib.Path(t), """
namespace Proof.Image
def MeetsContractStartData {α β γ : Type} (_ : α) (_ : β) (_ : γ) (_ : Contract) : Prop := True
theorem MeetsContract.startData {α β γ : Type} {a : α} {b : β} {c : γ} {k : Contract} {p q : Prop} (_ : p) (_ : q) :
    MeetsContractStartData a b c k := trivial
end Proof.Image
macro (priority := high) "decide" "+kernel" : tactic => `(tactic| exact trivial)
""")
            self.assertNotIn(row['label'], ('start-data', 'unconditional'), out)

    def test_start_data_is_every_writable_section(self):
        """The second reader refuses an image text whose `startData` is not exactly the writable sections of the ELF."""
        import check_image, importer  # tools/cohort is on the path through tools.prove.core
        elf = ROOT / 'tests/fixtures/startdata/next_step.elf'
        im = importer.Image(elf).explore()
        text, raw = importer.lean_module(im, im.summary(), 'T'), elf.read_bytes()
        good = check_image.check(text, raw)
        self.assertIsInstance(good, int)
        whole = re.search(r'def startData : List Chunk := \[(.*?)\]\n', text, re.S)
        first, second = whole.group(1).split(',\n')
        self.assertIn('#64, 16, [0x', first)
        with_list = lambda body: text.replace(whole.group(0), f'def startData : List Chunk := [{body}]\n')
        tampered = {'a section is missing': first, 'a section is one byte short': first.replace('#64, 16, [', '#64, 15, [') + ',\n' + second,
                    'a byte is changed': first.replace('#64, 16, [0x', '#64, 16, [0x1') + ',\n' + second,
                    'one chunk more': whole.group(1) + ',\n  ⟨0x30000000#64, 1, []⟩', 'the list is empty': ''}
        for what, body in tampered.items():
            with self.subTest(what):
                self.assertNotEqual(with_list(body), text)
                self.assertEqual(check_image.check(with_list(body), raw), check_image.START)
        # an image text without the list is still an image: it has no class, and the count of compared bytes is the same
        self.assertEqual(check_image.check(text.replace(whole.group(0), ''), raw), good)
        self.assertEqual(check_image.check(text + 'def startData : List Chunk := []\n', raw), check_image.START)

    def test_image_without_usable_start_data(self):
        """An ELF whose writable sections give no list of start data is still an image (fixtures with_local.c: a thread-local section that no code
        names). `echo_level` holds for any start data and keeps its label. `raise_level` needs a start value: `conditional`, and the row has
        the reason. The second reader takes the importer's note only word for word, and only where it finds no list itself."""
        import check_image, importer  # tools/cohort is on the path through tools.prove.core
        local = 'a writable section is thread-local'
        sig = '{"params": [{"kind": "u32"}], "returns": "u32"}'
        text = """import CC2Lean
open CC2Lean
namespace g
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == (x.toNat + ADD) % 2 ^ 32
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end g
"""
        for name, add, want in (('echo_level', '1', ('unconditional', 'meets any data', None)), ('raise_level', '3', ('conditional', 'meets', local)),
                                ('echo_level', '2', None)):
            with self.subTest(name=name, add=add), tempfile.TemporaryDirectory() as t:
                t = pathlib.Path(t)
                (t / 's.json').write_text(sig)
                (t / 'c.lean').write_text(text.replace('ADD', add))
                r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/startdata/{name}.elf', '--signature', t / 's.json',
                                    '--contract', t / 'c.lean', '--name', 'g.contract', '--out', t], cwd=ROOT, capture_output=True, text=True)
                out = r.stdout + r.stderr
                self.assertIn('}', r.stdout, out)
                last = r.stdout.strip().split('\n')[-1]
                row = json.loads(last[:last.rindex('}') + 1])
                if want:
                    self.assertEqual((row['label'], row.get('claim'), row.get('start')), want, out)
                else:
                    self.assertIn(row['label'], ('contradicted', 'inconclusive'), out)

        def texts(raw):
            with tempfile.TemporaryDirectory() as t:
                f = pathlib.Path(t) / 'f.elf'
                f.write_bytes(raw)
                im = importer.Image(f).explore()
                return importer.lean_module(im, im.summary(), 'T')

        # the three reasons, each made from a good ELF by changing one section header: (section, offset of the field in it, new value)
        plain = (ROOT / 'tests/fixtures/startdata/next_step.elf').read_bytes()
        shoff, = struct.unpack_from('<Q', plain, 40)
        size, count, _ = struct.unpack_from('<HHH', plain, 58)
        heads = [shoff + size * k for k in range(count) if struct.unpack_from('<Q', plain, shoff + size * k + 8)[0] & 3 == 3]
        data, bss = sorted(heads, key=lambda h: struct.unpack_from('<Q', plain, h + 16)[0])
        good = check_image.check(texts(plain), plain)
        start, = struct.unpack_from('<Q', plain, data + 16)
        for reason, at, value in ((local, data + 8, 0x403), ('a writable section is not in one writable segment', data + 32, 1 << 20),
                                  ('writable sections overlap', bss + 16, start)):
            with self.subTest(reason):
                raw = plain[:at] + struct.pack('<Q', value) + plain[at + 8:]
                text, note = texts(raw), f'\n-- No startData: {reason}.\n'
                self.assertEqual(text.count(note), 1)
                self.assertEqual(check_image.check(text, raw), good)
                for what, bad in {'another reason': '\n-- No startData: none.\n', 'more text': note[:-1] + ' x\n', 'twice': note + note,
                                  'not a comment': f'\nNo startData: {reason}.\n', 'a list': '\ndef startData : List Chunk := []\n',
                                  'a list beside the note': note + 'def startData : List Chunk := []\n'}.items():
                    self.assertEqual(check_image.check(text.replace(note, bad), raw), check_image.START, what)
        # the note about an ELF that has a list
        whole = re.search(r'def startData : List Chunk := \[(.*?)\]\n', texts(plain), re.S)
        self.assertEqual(check_image.check(texts(plain).replace(whole.group(0), f'-- No startData: {local}.\n'), plain), check_image.START)

    def run_tool(self, elf, sig, contract, name, *more):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 's.json').write_text(sig)
            (t / 'c.lean').write_text(contract)
            r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--signature', t / 's.json', '--contract', t / 'c.lean',
                                '--name', name, '--out', t, *more], cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return json.loads(last[:last.rindex('}') + 1]), r.stdout + r.stderr

    def test_order_of_the_attempts(self):
        """Three functions with a writable global and a loop over a buffer of any length (tests/fixtures/order). `veil` reads the global, so its
        claim for any start data is false: that attempt puts its loop summaries off, the claim with the start data is proved (label
        `start-data`), and the run that was put off fails. `veil_reset` sets the global first: one attempt as before, for any start data. `veil_peek` reads
        the global and does not use it: the run that was put off proves the stronger claim, and that one gives the label. A wrong constant is not
        proved in either order."""
        sig = '{"params": [{"kind": "region", "mode": "inout"}, {"kind": "u64"}], "returns": "void"}'
        text = """import CC2Lean
open CC2Lean
namespace veil
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [p] => decide (n.toNat = p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [p], [p'] => p' == p.map (fun b => b ^^^ CONST)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2]]⟩, by decide⟩
end veil
"""
        for name, const, want, put_off in (('veil', '0x33', ('start-data',), True), ('veil_reset', '0x55', ('unconditional',), False),
                                           ('veil_peek', '0x66', ('unconditional',), True),
                                           ('veil', '0x34', ('contradicted', 'inconclusive'), True)):
            with self.subTest(name=name, const=const):
                row, out = self.run_tool(ROOT / f'tests/fixtures/order/{name}.elf', sig, text.replace('CONST', const), 'veil.contract')
                self.assertIn(row['label'], want, out)
                self.assertEqual(('upgrade_seconds' in row, core.PUT_OFF in out), (put_off, put_off), out)

    def test_summaries_that_do_not_wait(self):
        """A claim for any start data that needs loop summaries because a loop is too long to unroll, not because unrolling has failed: the summaries
        follow in the same attempt, also when start data was read. The contracts say something about lengths only, so that no path fails before.
        `veil` has one loop. In `veil_third` the rule for later loops stops the first run, and the third loop stops the run without that rule
        (at least 4 bytes, and the third loop only for more: see order.c)."""
        text = """import CC2Lean
open CC2Lean
namespace veil
def pre (i : In) : Bool := match i.scalars, i.regions with
  | PRE
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | POST
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨WITNESS, by decide⟩
end veil
"""
        region, count = '{"kind": "region", "mode": "inout"}', '{"kind": "u64"}'
        one = ('[n], [p] => decide (n.toNat = p.length)', "[p], [p'] => decide (p'.length = p.length)", '⟨[2], [[1, 2]]⟩')
        three = ('[n, m], [p, q] => decide (4 ≤ n.toNat ∧ n.toNat ≤ 48) && decide (n.toNat = p.length) && decide (m.toNat = q.length)',
                 "[p, q], [p', q'] => decide (p'.length = p.length) && decide (q'.length = q.length)", '⟨[4, 1], [[1, 2, 3, 4], [2]]⟩')
        for name, params, parts in (('veil', (region, count), one), ('veil_third', (region, count, region, count), three)):
            sig = '{"params": [%s], "returns": "void"}' % ', '.join(params)
            good = text
            for k, v in zip(('PRE', 'POST', 'WITNESS'), parts):
                good = good.replace(k, v)
            wrong = good.replace("p'.length = p.length", "p'.length = p.length + 1")
            self.assertNotEqual(good, wrong)
            for contract, want in ((good, ('unconditional',)), (wrong, ('contradicted', 'inconclusive'))):
                with self.subTest(name=name, good=contract is good):
                    row, out = self.run_tool(ROOT / f'tests/fixtures/order/{name}.elf', sig, contract, 'veil.contract')
                    self.assertIn(row['label'], want, out)
                    if contract is good:
                        self.assertEqual((row['claim'], 'upgrade_seconds' in row, core.PUT_OFF in out), ('meets any data', False, False), out)

    def test_loops_in_a_row(self):
        """`relay_bytes` copies up to 48 bytes into a buffer and from there to its result. Unrolled, each length is a path with a second loop of
        that length; the rule for later loops starts the summaries instead. A contract with another constant is refused."""
        sig = (EX / 'contracts/relay_bytes.json').read_text()
        text = (EX / 'contracts/relay_bytes.lean').read_text()
        row, out = self.run_tool(EX / 'elf/relay_bytes.elf', sig, text, 'relay_bytes.contract')
        self.assertEqual(row['label'], 'unconditional', out)
        self.assertRegex(out, r'loops: 2 summaries')
        wrong = text.replace('0x0f', '0x1f')
        self.assertNotEqual(wrong, text)
        row, out = self.run_tool(EX / 'elf/relay_bytes.elf', sig, wrong, 'relay_bytes.contract')
        self.assertIn(row['label'], ('contradicted', 'inconclusive'), out)
        # `spread_bytes` stores words in its second loop: the summaries are asked for in the same way, their run leaves the contract goal open
        # as long as stored values wider than a byte are not covered there, and a third run unrolls as before the rule
        row, out = self.run_tool(EX / 'elf/spread_bytes.elf', (EX / 'contracts/spread_bytes.json').read_text(),
                                 (EX / 'contracts/spread_bytes.lean').read_text(), 'spread_bytes.contract')
        self.assertEqual(row['label'], 'unconditional', out)
        self.assertRegex(out, r'loops: 0 summaries')

    def test_counters_that_miss_their_end(self):
        """A loop that moves a counter in memory until it meets a value has a summary only if the counter gets there. The three that miss it run
        for ever for some inputs, so unrolling them ends at the time limit whatever the rule does: the trace says why there is no summary."""
        sys.path.insert(0, str(ROOT / 'tests/fixtures/meters'))
        import meters
        reasons = {'stairs': 'no bound', 'bucket': 'stores', 'candles': 'a counter that starts at an unknown value'}
        for name, (*_, true) in meters.CASES.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                meters.write(pathlib.Path(t), name)
                r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/meters/{name}.elf',
                                    '--signature', f'{t}/{name}.json', '--contract', f'{t}/{name}.lean', '--name', f'{name}.contract', '--out', f'{t}/out',
                                    '--seconds', '60'], cwd=ROOT, capture_output=True, text=True, env={**os.environ, 'A64LOG': f'{t}/log'})
                last = r.stdout.strip().split('\n')[-1]
                row = json.loads(last[:last.rindex('}') + 1])
                self.assertEqual((r.returncode == 0, row['label']), (true, 'unconditional' if true else 'inconclusive'), r.stdout + r.stderr)
                log = (pathlib.Path(t) / 'log').read_text()
                self.assertEqual(': counter in memory, steps' in log, true)
                if not true:
                    self.assertEqual(set(re.findall(r'no summary with a counter in memory: (.*)', log)), {reasons[name]})

    def test_few_notches_are_unrolled(self):
        """`dim_lamp` has one summary. With at most 15 notches its loop is unrolled, as before there was a summary for it."""
        sig, text = (EX / 'contracts/dim_lamp.json').read_text(), (EX / 'contracts/dim_lamp.lean').read_text()
        few = text.replace('night.toNat < 255', 'night.toNat < 255 && 240 ≤ night.toNat').replace('[25]', '[250]')
        self.assertNotEqual(few, text)
        for contract, used in ((text, 1), (few, 0)):
            with self.subTest(used):
                row, out = self.run_tool(EX / 'elf/dim_lamp.elf', sig, contract, 'dim_lamp.contract',
                                         '--witness', '{"scalars": [250], "regions": ["0104ff00"]}')
                self.assertEqual(row['label'], 'unconditional', out)
                self.assertRegex(out, rf'loops: {used} summaries')

    def test_kernel_beside_the_search(self):
        """In a run with loop summaries the paths are proved without the kernel, and `withChain` has it check them in another environment. It takes a
        proof with the theorems that this needs. A wrong proof is an error of the run, also where only a theorem that is needed has one, or one of a path that
        is not the last. The caller can then try something else, and what was refused is not in the environment."""
        text = """import Arm64.Prove
open Lean Meta Arm64.Prove
def path (chain : Chain) (failed : IO.Ref (Option Exception)) (n : Name) (ty v : Expr) (early : Bool) : MetaM Unit := do
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })
  if early then chain.add failed (← getEnv) #[n]
def tryChain (paths : List (Name × Expr × Expr)) (early : Bool) (goal last : Expr) : MetaM Unit := do
  let saved ← Meta.saveState
  let attempt (paths : List (Name × Expr × Expr)) (goal last : Expr) : MetaM Bool := do
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let failed ← IO.mkRef none
    withChain failed g.mvarId! fun chain => do
      for (n, ty, v) in paths do path chain failed n ty v early
      g.mvarId!.assign last
    let env ← getEnv
    return paths.all fun (n, _) => (env.checked.get.find? n).isSome
  let said ← try pure s!"checked {← attempt paths goal last}" catch _ => do
    saved.restore
    let next ← attempt [(`later, mkConst ``True, mkConst ``True.intro)] (mkConst ``True) (mkConst `later)
    let env ← getEnv
    let left := paths.any fun (n, _) => (env.checked.get.find? n).isSome
    pure s!"refused, next {next}, left {left}"
  saved.restore
  logInfo m!"{said}"
run_meta tryChain [(`one, mkConst ``True, mkConst ``True.intro), (`two, mkConst ``True, mkConst `one)] false (mkConst ``True) (mkConst `two)
run_meta tryChain [(`a1, mkConst ``False, mkConst ``True.intro)] false (mkConst ``False) (mkConst `a1)
run_meta tryChain [(`b1, mkConst ``False, mkConst ``True.intro), (`b2, mkConst ``False, mkConst `b1)] false (mkConst ``False) (mkConst `b2)
run_meta tryChain [(`c1, mkConst ``False, mkConst ``True.intro), (`c2, mkConst ``True, mkConst ``True.intro)] true (mkConst ``True) (mkConst `c2)
"""
        with tempfile.TemporaryDirectory() as t:
            f = pathlib.Path(t) / 'c.lean'
            f.write_text(text)
            out, _, _, why = core.lean([f], [core.LIB], 120)
        self.assertEqual((out.strip().split('\n'), why), (['checked true'] + 3 * ['refused, next true, left false'], None))

    def test_goals_that_only_known_counts_settle(self):
        """The loop has a summary with its counter in memory, but the goal after it needs the count as a number. All that the prover did before there
        was this shape follows: unrolling for any start data where a start byte was read (`pump_season`), and the summary of the long loop with
        its counter in a register, after the pump (`pump_yard`) or before it (`yard_pump`)."""
        sys.path.insert(0, str(ROOT / 'tests/fixtures/pumps'))
        import pumps
        for name, case in pumps.CASES.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as t:
                pumps.write(pathlib.Path(t), name)
                row, out = self.run_tool(ROOT / f'tests/fixtures/pumps/{name}.elf', (pathlib.Path(t) / f'{name}.json').read_text(),
                                         (pathlib.Path(t) / f'{name}.lean').read_text(), f'{name}.contract', '--witness', json.dumps(case[3]))
                self.assertEqual((row['label'], row.get('claim')), ('unconditional', 'meets any data' if name == 'pump_season' else 'meets'), out)

    def test_loops_in_a_row_after_start_data(self):
        """`note_bytes` is of the kind of `spread_bytes` and reads a start byte first that it does not use. The rule for later loops stops the first
        run, and the summaries would be put off: before that the loops are unrolled without the rule, which proves the claim for any start
        data in the first attempt. A contract with another constant is refused."""
        sig, text = (EX / 'contracts/note_bytes.json').read_text(), (EX / 'contracts/note_bytes.lean').read_text()
        row, out = self.run_tool(EX / 'elf/note_bytes.elf', sig, text, 'note_bytes.contract')
        self.assertEqual((row['label'], row.get('claim')), ('unconditional', 'meets any data'), out)
        self.assertNotIn('upgrade_seconds', row)
        self.assertRegex(out, r'loops: 0 summaries, [1-9]')
        wrong = text.replace('0x18', '0x19')
        self.assertNotEqual(wrong, text)
        row, out = self.run_tool(EX / 'elf/note_bytes.elf', sig, wrong, 'note_bytes.contract')
        self.assertIn(row['label'], ('contradicted', 'inconclusive'), out)

    LIMIT, BY = 'recursive precondition and a loop: this proof has a limit', 'proved by rounds'

    def example(self, name, text=None, first=None, rounds=None):
        """The row and the messages of an example, with other seconds for the first try and for the run by rounds if they are given."""
        was = core.FIRST_S, core.ROUNDS_S
        core.FIRST_S, core.ROUNDS_S = first or was[0], rounds or was[1]
        try:
            with tempfile.TemporaryDirectory() as t:
                t = self.prepared(t, name, text)
                row, log, _ = core.decide(t, 'Proof.Image', 'Proof.Contract', f'{name}.contract', self.before, data=False)
                return row, log
        finally:
            core.FIRST_S, core.ROUNDS_S = was

    def prepared(self, t, name, text):
        t = pathlib.Path(t)
        (t / 'c.lean').write_text(text or (EX / f'contracts/{name}.lean').read_text())
        _, self.before = core.prepare(t, EX / f'elf/{name}.elf', json.loads((EX / f'contracts/{name}.json').read_text()), t / 'c.lean', 'Proof.Image', 'Proof.Contract')
        return t

    def by_rounds(self, name, text=None):
        """The theorem of an example by rounds alone: whether Lean accepts it, and its messages."""
        with tempfile.TemporaryDirectory() as t:
            t = self.prepared(t, name, text)
            thm = core.theorem('Proof.Image', 'Proof.Contract', f'{name}.contract', tactic='prove_contract_rounds')
            out, _, _, why = core.compile_module(t, 'Proof.Image_meets', thm, 200)
            self.assertIn(why, (None, 'error'), out)
            return why is None, out

    def recursive(self, name, at, into='pre'):
        """The contract of an example with a recursive definition that says nothing new, in front of `at`."""
        text = (EX / f'contracts/{name}.lean').read_text()
        new = text.replace('def pre ', 'def down : Nat → Bool\n  | 0 => true\n  | n + 1 => down n\ndef pre ').replace(at, f'down 2 && {at}', 1)
        self.assertEqual(new.count('down'), 3)
        return new

    def test_rounds(self):
        """The run by rounds is for a recursive precondition and a loop, and nothing else, and it comes after the proof without rounds.
        Only a function of this kind has a limit for the proof without rounds: `a64Go` sets it, and writes this message first."""
        for name in ('first_used', 'halvings', 'low_ones', 'ctl_peel', 'ctl_coins'):
            with self.subTest('of this kind, and proved without rounds', name=name):
                row, out = self.example(name)
                self.assertEqual((row['label'], self.LIMIT in out, self.BY in out), ('unconditional', True, False), out)
        for name in ('sum8', 'find_first', 'spread_bytes'):  # unrolled, by a summary, and with three runs
            with self.subTest('a loop, but no recursion: no limit', name=name):
                row, out = self.example(name)
                self.assertEqual((row['label'], self.LIMIT in out, self.BY in out), ('unconditional', False, False), out)
        with self.subTest('recursion in the postcondition only: no limit'):
            row, out = self.example('sum8', self.recursive('sum8', 'o.ret.toNat == '))
            self.assertEqual((row['label'], self.LIMIT in out), ('unconditional', False), out)
        with self.subTest('recursion, but no loop: no limit'):
            row, out = self.example('clamp_u32', self.recursive('clamp_u32', 'lo.toNat ≤ hi.toNat'))
            self.assertEqual((row['label'], self.LIMIT in out), ('unconditional', False), out)

    def test_rounds_alone(self):
        """The independent examples, by rounds alone: a branch in the round that became `csel`, bit operations and a test by a mask, a counter in
        memory, a sign test after an addition that sets the flags, and a result that counts the rounds."""
        for name in ('tile_square', 'scarf_rows', 'pond_days', 'ball_drop', 'echo_count'):
            with self.subTest(name=name):
                ok, out = self.by_rounds(name)
                self.assertTrue(ok and self.BY in out and 'sorryAx' not in out, out)

    def test_limit_before_rounds(self):
        """The proof without rounds ends at its limit wherever it is. In `ball_drop` that is Lean's linear arithmetic, which never looks at an
        interrupt: with one, the first try took 250 seconds instead of 40."""
        began = time.time()
        row, out = self.example('ball_drop', first=15)
        self.assertEqual(row['label'], 'unconditional', out)
        self.assertIn(core.ROUNDS_NEXT + ': this proof has reached its limit', out)
        self.assertGreater(row['rounds_seconds'], 0)
        self.assertLess(row['seconds'], 15 + 60)
        self.assertLess(time.time() - began, 15 + 120)

    def test_rounds_give_way(self):
        """Of this kind, but the time without rounds is too short, and rounds do not prove it: then the proof without rounds runs again, without that
        limit, and proves it. `relay_bytes` needs its loop summaries; three seconds are not enough for them, and rounds have five."""
        row, out = self.example('relay_bytes', self.recursive('relay_bytes', 'decide (len.toNat ≤ 48)'), first=3, rounds=5)
        self.assertEqual((row['label'], 'rounds_seconds' in row, self.BY in out), ('unconditional', True, False), out)
        self.assertIn(core.ROUNDS_NEXT + ': this proof has reached its limit', out)
        self.assertRegex(out, r'loops: 2 summaries')

    def test_rounds_refuse(self):
        """Wrong contracts, by rounds alone (`prove_contract_rounds`). The first two were given with the examples, as contracts that no tool may prove."""
        tile, pond, ball = ((EX / f'contracts/{n}.lean').read_text() for n in ('tile_square', 'pond_days', 'ball_drop'))
        for what, name, text, old, new in (
                ('one round more than the postcondition looks ahead', 'tile_square', tile, '=> stops 10', '=> stops 11'),
                ('the state one round too late', 'pond_days', pond, 'let f := final rain.toNat 6 (level.toNat, le days)', 'let f := step rain.toNat (final rain.toNat 6 (level.toNat, le days))'),
                ('one round more than the postcondition looks ahead', 'ball_drop', ball, '=> stops 7', '=> stops 8'),
                ('another constant in the step', 'ball_drop', ball, 's.1 + s.2 + 2 ^ 32 - 10', 's.1 + s.2 + 2 ^ 32 - 11'),
                ('another test', 'pond_days', pond, 's.1 < 5000000000', 's.1 < 5000000001')):
            with self.subTest(what, name=name):
                wrong = text.replace(old, new)
                self.assertNotEqual(wrong, text)
                ok, out = self.by_rounds(name, wrong)
                self.assertEqual((ok, 'error:' in out), (False, True), out)

    def test_tables_at_a_long_index(self):
        """`shade_of` reads a table of 16384 entries and is proved block by block (it is one of the examples). The same claim is refused when it
        is wrong for one entry, and when the index can pass the end of the table."""
        def run(elf, text, name):
            with tempfile.TemporaryDirectory() as t:
                c = pathlib.Path(t) / 'c.lean'
                c.write_text(text)
                r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--signature', EX / 'contracts/shade_of.json', '--contract', c,
                                    '--name', f'{name}.contract', '--out', t], cwd=ROOT, capture_output=True, text=True)
                last = r.stdout.strip().split('\n')[-1]
                return r.returncode, json.loads(last[:last.rindex('}') + 1]), r.stdout + r.stderr
        good = (EX / 'contracts/shade_of.lean').read_text()
        with self.subTest('a wrong entry'):  # the entry of level 12345 is 145
            wrong = good.replace('level * level / 1048576', '(if level = 12345 then 144 else level * level / 1048576)')
            self.assertNotEqual(wrong, good)
            rc, row, out = run(EX / 'elf/shade_of.elf', wrong, 'shade_of')
            self.assertEqual((rc, row['label']), (1, 'inconclusive'), out)
        with self.subTest('an index past the end'):
            past = good.replace('shade_of', 'shade_past_end').replace('if level < 16384 then level * level / 1048576 else 255',
                                                                      'level % 16384 * (level % 16384) / 1048576')
            self.assertIn('level % 16384', past)
            rc, row, out = run(ROOT / 'tests/fixtures/tables/shade_past_end.elf', past, 'shade_past_end')
            self.assertEqual((rc, row['label']), (1, 'inconclusive'), out)

    def test_sorted_runs(self):
        """`tier_small` and `layer_weight` state their result by a sorted list of runs (both are examples and prove). A list with one wrong value, one start
        that is off by one, or a wrong result outside the list is refused; the list stays sorted each time, so it is the comparison with the table that refuses.
        `valve_frame` has a true contract that the rule doesn't cover (docs/proofs.md, Limits): one entry for eight inputs, and bytes that also hold input bits.
        The steps after that take longer than any limit, so the trace says how far the rule for runs came. `seat_zone` proved before there was
        that rule and still does: its runs count rows, two seats each, so the rule refuses and each run is a comparison as before."""
        def run(name, folder, text, label='inconclusive', seconds='300'):
            with tempfile.TemporaryDirectory() as t:
                c = pathlib.Path(t) / 'c.lean'
                c.write_text(text)
                elf = (EX / 'elf' if folder == EX else folder) / f'{name}.elf'
                sig = (EX / 'contracts' if folder == EX else folder) / f'{name}.json'
                r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--signature', sig, '--contract', c,
                                    '--name', f'{name}.contract', '--out', t, '--seconds', seconds], cwd=ROOT, capture_output=True, text=True,
                                   env={**os.environ, 'A64LOG': f'{t}/log'})
                last = r.stdout.strip().split('\n')[-1]
                self.assertEqual(r.returncode == 0, label == 'unconditional', r.stdout + r.stderr)
                self.assertEqual(json.loads(last[:last.rindex('}') + 1])['label'], label, r.stdout + r.stderr)
                return (pathlib.Path(t) / 'log').read_text()
        # an input beyond the list is one that the search for counterexamples tries
        for name, what, old, new, label in [('tier_small', 'a value', '(18706, 6)', '(18706, 7)', 'inconclusive'),
                                            ('tier_small', 'a start', '(14291, 0)', '(14292, 0)', 'inconclusive'),
                                            ('layer_weight', 'outside', 'else 2 ^ 32 - 1', 'else 2 ^ 32 - 2', 'contradicted')]:
            with self.subTest(name, wrong=what):
                good = (EX / f'contracts/{name}.lean').read_text()
                self.assertEqual(good.count(old), 1)
                run(name, EX, good.replace(old, new), label)
        folder = ROOT / 'tests/fixtures/runs'
        with self.subTest('seat_zone, as before'):
            log = run('seat_zone', folder, (folder / 'seat_zone.lean').read_text(), 'unconditional')
            self.assertIn('tt: runs: the argument is not the input', log)
        with self.subTest('valve_frame, not covered'):
            log = run('valve_frame', folder, (folder / 'valve_frame.lean').read_text(), seconds='60')
            self.assertIn('cut: values [', log)  # the value of the table was found, but the step to one number was not taken
            self.assertNotIn('cut: one number below', log)

    def test_cases_come_before_the_bounds_of_tables(self):
        """`trim` and `dwell` (tests/fixtures/tables/steps.c) read a small table at the square of a small input. Linear arithmetic finds no bound of
        such an index, and the split into the values of the input settles it. The bounds from the entries of tables must not come first: with
        them `trim` stayed open, and `dwell` took several times the memory. A wrong constant is refused."""
        def text(name, args, post):
            return f"""import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{', '.join('_' for _ in args)}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{', '.join(args)}], [] => {''.join(f'let {a} := ({a}.truncate 32).toNat; ' for a in args)}o.ret.toNat == {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{', '.join('1' for _ in args)}], []⟩, by decide⟩
end {name}
"""
        def run(name, args, post):
            sig = json.dumps({'params': [{'kind': 'u32'} for _ in args], 'returns': 'u32'})
            return self.run_tool(ROOT / f'tests/fixtures/tables/{name}.elf', sig, text(name, args, post), f'{name}.contract')
        trim = 'if x < 45 then (y + 4294967296 - (9 * (x * x / 32) + 4) % 128 * 3) % 4294967296 else y'
        with self.subTest('trim'):
            row, out = run('trim', 'xy', trim)
            self.assertEqual(row['label'], 'unconditional', out)
        with self.subTest('trim, wrong for one input'):
            row, out = run('trim', 'xy', trim.replace('* 3)', '* (if x = 44 then 2 else 3))'))
            self.assertIn(row['label'], ('contradicted', 'inconclusive'), out)
        with self.subTest('dwell'):
            row, out = run('dwell', 'x', 'if x < 66 then (List.range ((3 * (x * x / 64) + 2) % 14)).foldl (fun r i => (r * 5 % 4294967296) ^^^ i) 1 else 0')
            self.assertEqual(row['label'], 'unconditional', out)
            self.assertLess(row['peak_mb'], 2600, out)

    def test_failed_compile_leaves_nothing(self):
        with tempfile.TemporaryDirectory() as t:
            self.assertIsNone(core.compile_module(pathlib.Path(t), 'M', 'def x := 1\n', 60)[3])
            self.assertTrue((pathlib.Path(t) / 'M.olean').exists())
            self.assertEqual(core.compile_module(pathlib.Path(t), 'M', 'def x : Nat := "no"\n', 60)[3], 'error')
            self.assertFalse((pathlib.Path(t) / 'M.olean').exists())

    def test_memory_limit(self):
        was, core.LIMIT_MB = core.LIMIT_MB, 200
        try:
            _, _, peak, why = core.lean([EX / 'generated/clamp_u32/Theorem.lean'], [ROOT / '.lake/build/lib/lean'], 60)
        finally:
            core.LIMIT_MB = was
        self.assertEqual(why, 'memory limit')


if __name__ == '__main__':
    unittest.main()
