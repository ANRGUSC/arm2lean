"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import hashlib, json, os, pathlib, re, shutil, struct, subprocess, sys, tempfile, unittest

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

    def run_tool(self, elf, sig, contract, name, before=None):
        """The tool on one function. `before`: Python lines that run first in the same process, with `core` imported."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 's.json').write_text(sig)
            (t / 'c.lean').write_text(contract)
            start = ["-m", "tools.prove"]
            if before:
                start = ["-c", f"import runpy\nfrom tools.prove import core\n{before}\nrunpy.run_module('tools.prove', run_name='__main__')"]
            r = subprocess.run([sys.executable, *start, '--elf', elf, '--signature', t / 's.json', '--contract', t / 'c.lean',
                                '--name', name, '--out', t], cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return json.loads(last[:last.rindex('}') + 1]), r.stdout + r.stderr

    def test_order_of_the_attempts(self):
        """Three functions with a writable global and a loop over a buffer (tests/fixtures/order). `veil` reads the global, so its claim for any start
        data is false. `veil_reset` sets the global first, `veil_peek` reads it and does not use it: true for any start data.
        Buffers of any length: the loop is too long to unroll, so the first attempt goes on with its summaries at once and puts nothing off.
        Buffers of up to 8 bytes: unrolling `veil` fails, the first attempt puts its summaries off, the claim with the start data is
        proved, and the run that was put off fails. A wrong constant is not proved in any order.
        The last part makes every first attempt put its summaries off, to have both ends of the run that was put off: it fails for `veil`
        (label `start-data`), and for `veil_peek` it proves the stronger claim, and that one gives the label."""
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
        short = text.replace('decide (n.toNat = p.length)', 'decide (n.toNat = p.length ∧ p.length ≤ 8)')
        self.assertNotEqual(short, text)
        off = f"""was = core.theorem
core.theorem = lambda *a: was(*a[:-1], 'fail "{core.PUT_OFF}"' if a[-1] == 'prove_contract_early' else a[-1])"""
        no = ('contradicted', 'inconclusive')
        for name, const, want, put_off, text, before in (
                ('veil', '0x33', ('start-data',), False, text, None), ('veil_reset', '0x55', ('unconditional',), False, text, None),
                ('veil_peek', '0x66', ('unconditional',), False, text, None), ('veil', '0x34', no, False, text, None),
                ('veil', '0x33', ('start-data',), True, short, None), ('veil_peek', '0x66', ('unconditional',), False, short, None),
                ('veil', '0x34', no, True, short, None),
                ('veil', '0x33', ('start-data',), True, text, off), ('veil_peek', '0x66', ('unconditional',), True, text, off),
                ('veil', '0x34', no, True, text, off)):
            with self.subTest(name=name, const=const, short=text is short, forced=bool(before)):
                row, out = self.run_tool(ROOT / f'tests/fixtures/order/{name}.elf', sig, text.replace('CONST', const), 'veil.contract', before)
                self.assertIn(row['label'], want, out)
                self.assertEqual(('upgrade_seconds' in row, core.PUT_OFF in out), (put_off, put_off), out)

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
