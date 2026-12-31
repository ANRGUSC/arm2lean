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
