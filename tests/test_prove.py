"""The proof tool: a theorem about no input doesn't count, limits are enforced, the image is compared with the ELF."""
import json, pathlib, shutil, subprocess, sys, tempfile, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EX = ROOT / 'examples/functions'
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

    def test_start_values_of_globals(self):
        """`once_at_start` returns a global that it then changes: proved for its start value in the ELF only."""
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            for name, want in (('once_at_start', 'conditional'), ('writes_first', 'unconditional')):
                with self.subTest(name):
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
""")
                    r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', ROOT / f'tests/fixtures/globals/{name}.elf',
                                        '--signature', t / 's.json', '--contract', t / 'c.lean', '--name', 'g.contract', '--out', t], cwd=ROOT, capture_output=True, text=True)
                    last = r.stdout.strip().split('\n')[-1]
                    self.assertEqual(json.loads(last[:last.rindex('}') + 1])['label'], want, r.stdout + r.stderr)

    def run_tool(self, elf, sig, contract, name):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 's.json').write_text(sig)
            (t / 'c.lean').write_text(contract)
            r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', elf, '--signature', t / 's.json', '--contract', t / 'c.lean',
                                '--name', name, '--out', t], cwd=ROOT, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            return json.loads(last[:last.rindex('}') + 1]), r.stdout + r.stderr

    def test_order_of_the_attempts(self):
        """Two functions with a writable global and a loop over a buffer of any length (tests/fixtures/order). `veil` reads the global, so its
        claim for any start data is false: that attempt puts its loop summaries off, the claim with the start data is proved, and the run
        that was put off fails. `veil_reset` sets the global first: one attempt as before, for any start data. A wrong constant is not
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
        for name, const, want, put_off in (('veil', '0x33', ('conditional',), True), ('veil_reset', '0x55', ('unconditional',), False),
                                           ('veil', '0x34', ('contradicted', 'inconclusive'), True)):
            with self.subTest(name=name, const=const):
                row, out = self.run_tool(ROOT / f'tests/fixtures/order/{name}.elf', sig, text.replace('CONST', const), 'veil.contract')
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
