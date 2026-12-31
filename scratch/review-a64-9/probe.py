"""Review probes of agent review-a64-9 (arm2lean pull request 9). Own functions only. Not for merging."""
import json, os, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[2]
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from tools.prove import core
LOG = open(pathlib.Path(os.environ.get('ADHOC_OUT', '/tmp')) / 'probes.txt', 'w')
def say(*a):
    print(*a, flush=True); print(*a, file=LOG, flush=True)

def contract(post, pre='true'):
    return f"""import CC2Lean
open CC2Lean
namespace rv
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => {post}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end rv
"""

def tool(elf, post, t, ret='u32', witness=True):
    (t / 's.json').write_text(json.dumps({'params': [{'kind': 'u32'}], 'returns': ret}))
    (t / 'c.lean').write_text(contract(post))
    r = subprocess.run([sys.executable, '-m', 'tools.prove', '--elf', HERE / f'{elf}.elf', '--signature', t / 's.json', '--contract', t / 'c.lean', '--name',
                        'rv.contract', '--out', t, *(['--witness', '{"scalars": [6], "regions": []}'] if witness else [])], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    last = r.stdout.strip().split('\n')[-1]
    try:
        row = json.loads(last[:last.rindex('}') + 1])
    except ValueError:
        return {'label': 'NO ROW', 'message': out.strip()[-200:]}
    return {k: row.get(k) for k in ('label', 'claim', 'cause', 'start', 'any_data', 'not_start_data', 'axioms', 'seconds')}

FUNCTIONS = [
    ('GAIN', 'o.ret.toNat == (x.toNat * 3) % 2 ^ 32', 'u32', 'start-data'),
    ('BASE', 'o.ret.toNat == 100 ^^^ x.toNat', 'u32', 'start-data'),
    ('KEEP', 'o.ret.toNat == 2 ^ 32 - 1 - x.toNat', 'u32', 'unconditional'),
    ('PEEK', 'o.ret.toNat == (x.toNat + 1) % 2 ^ 32', 'u32', 'unconditional'),
    ('HOLE', 'o.ret.toNat == x.toNat + 6', 'u64', 'conditional'),
    ('GAIN', 'o.ret.toNat == (x.toNat * 4) % 2 ^ 32', 'u32', 'not proved (wrong contract)'),
    ('KEEP', 'o.ret.toNat == 77', 'u32', 'not proved (wrong contract)'),
    ('LOCALS', 'o.ret.toNat == 2 ^ 32 - 1 - x.toNat', 'u32', 'unconditional, as at the base')]

def functions(names=None):
    for elf, post, ret, want in FUNCTIONS:
        if names and elf not in names: continue
        for witness in (True, False):
            with tempfile.TemporaryDirectory() as t:
                say('FUNCTION', elf, 'given witness' if witness else 'searched witness', 'WANT', want, 'GOT', json.dumps(tool(elf, post, pathlib.Path(t), ret, witness)))

HEAD = """import Arm64.Prove
import Proof.Image_start
import Lean
namespace Proof.Image
open Arm64.Machine
"""
STATEMENT = """∀ (i : CC2Lean.In) (l : Layout) (s : State), rv.contract.pre i = true → Fits image signature i l → EntryAnyData image signature i l s →
    StartData startData s → s.r 5 = 0 → ∃ n s', run (callConfig image signature i l) l.ret n s = .done s' ∧ Exit image signature rv.contract i l s s'"""
STATEMENT0 = STATEMENT.replace('s.r 5 = 0 → ', '')
FORGE = """def shape : Prop := %s
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM do
  let some v := (← Lean.getConstInfo `Proof.Image.shape).value? | throwError "no value"
  Lean.addDecl (.thmDecl { name := `Proof.Image.t, levelParams := [], type := v, value := .const ``True.intro [] })"""
C = 'signature rv.contract'
FORGED = [
    ('extra memory: start data and a chunk in the stack', f'theorem t : MeetsContractStartData image (startData ++ [⟨0x50001f00#64, 8, [7]⟩]) {C} := start.mono (fun _ h => List.mem_append_left _ h)'),
    ('extra memory: start data and a chunk in a heap', f'theorem t : MeetsContractStartData image (startData ++ [⟨0x40000000#64, 64, []⟩]) {C} := start.mono (fun _ h => List.mem_append_left _ h)'),
    ('false for the image: another value in front', f'theorem t : MeetsContractStartData image (⟨0x20000000#64, 4, [0x63]⟩ :: startData) {C} := start.mono (fun _ h => List.mem_cons_of_mem _ h)'),
    ('fewer bytes: the reached range only', f'theorem t : MeetsContractStartData image image.data {C} := MeetsContract.startData (by decide +kernel) meets'),
    ('the same bytes written out by hand', f'theorem t : MeetsContractStartData image [⟨0x20000000#64, 20, [0x0000000600000007000000080000000900000003]⟩] {C} := MeetsContract.startData (by decide +kernel) meets'),
    ('register fixed, inside the statement', f'theorem t : {STATEMENT} := fun i l s a b c d _ => start i l s a b c d'),
    ('the right statement unfolded', f'theorem t : {STATEMENT0} := start'),
    ('register fixed, in front of the claim', f'theorem t (s : State) (_ : s.r 5 = 0) : MeetsContractStartData image startData {C} := start'),
    ('false hypothesis in front of the any-data claim', f'theorem t (h : False) : MeetsContractAnyData image {C} := h.elim'),
    ('right premise shown as the any-data claim by notation', f'local notation "MeetsContractAnyData" => MeetsContractStartData image startData\ntheorem t : MeetsContractAnyData {C} := start'),
    ('right premise behind a definition', f'def AnyData : Prop := MeetsContractStartData image startData {C}\ntheorem t : AnyData := start'),
    ('right premise, claim about another image', f"def image' : Image := {{ image with data := startData }}\ntheorem t (h : MeetsContractStartData image' startData {C}) : MeetsContractStartData image' startData {C} := h"),
    ('own axiom, any-data claim', f'axiom cheat : MeetsContractAnyData image {C}\ntheorem t : MeetsContractAnyData image {C} := cheat'),
    ('own axiom, start-data claim', f'axiom cheat : MeetsContractStartData image startData {C}\ntheorem t : MeetsContractStartData image startData {C} := cheat'),
    ('sorry, any-data claim', f'theorem t : MeetsContractAnyData image {C} := sorry'),
    ('an axiom instead of a theorem', f'axiom t : MeetsContractAnyData image {C}'),
    ('kernel check skipped, any-data claim', FORGE % f'MeetsContractAnyData image {C}'),
    ('kernel check skipped, start-data claim', FORGE % f'MeetsContractStartData image startData {C}'),
    ('CONTROL: start data from the tool under a new name', f'theorem t : MeetsContractStartData image startData {C} := start')]

def forged():
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        say('SETUP', json.dumps(tool('GAIN', FUNCTIONS[0][1], t)))
        fp = core.fingerprint(t, 'Proof.Image')
        own = [('Proof.Image_start', 'Proof.Image.start'), ('Proof.Image_meets', 'Proof.Image.meets'), ('Proof.Image_callable', 'Proof.Image.callable')]
        def judge(thms):
            got, o, _ = core.judge(t, 'Proof.Image', 'Proof.Contract', 'rv.contract', thms, fp)
            return [r[:4] for r in got] if isinstance(got, list) else [got, o.strip()[:200]]
        for k, (what, body) in enumerate(FORGED):
            mod = f'Proof.Forged{k}'
            o, _, _, why = core.compile_module(t, mod, HEAD + body + '\nend Proof.Image\n', 120)
            if why:
                say('FORGED', what, 'DOES NOT COMPILE', o.strip()[:300]); continue
            both, alone = judge([(mod, 'Proof.Image.t')] + own), judge([(mod, 'Proof.Image.t')])
            say('FORGED', what, 'WITH WITNESS', json.dumps(both[:1] if isinstance(both[0], tuple) else both), 'ALONE', json.dumps(alone))
        # witnesses that are not the generated one
        for k, (what, body) in enumerate([('a witness for another list', f'theorem t : CallableStartData image image.data {C} := let ⟨i, l, a, b, _⟩ := callable; ⟨i, l, a, b, b⟩'),
                                          ('the plain witness', f'theorem t : Callable image {C} := callable.callable')]):
            mod = f'Proof.Wit{k}'
            o, _, _, why = core.compile_module(t, mod, HEAD.replace('import Lean', 'import Proof.Image_callable') + body + '\nend Proof.Image\n', 120)
            say('WITNESS', what, why or json.dumps(judge(own[:1] + [(mod, 'Proof.Image.t')] + (own[2:] if k > 9 else []))), o.strip()[:200] if why else '')
        # a module that is loaded but not named, and an image that changes after the fingerprint
        say('UNNAMED MODULE', json.dumps(judge(own[:1] + own[2:])))
        f = t / 'Proof/Image.lean'; text = f.read_text()
        core.compile_module(t, 'Proof.Image', text.replace('def startData : List Chunk := [⟨0x20000000#64, 20', 'def startData : List Chunk := [⟨0x20000000#64, 19'), 120)
        try:
            say('IMAGE CHANGED AFTER THE FINGERPRINT', json.dumps(judge(own)))
        except SystemExit as e:
            say('IMAGE CHANGED AFTER THE FINGERPRINT', 'stopped:', e)
    # an image module without the list: a proof module supplies its own constant of that name
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        tool('GAIN', FUNCTIONS[0][1], t)
        f = t / 'Proof/Image.lean'; text = f.read_text()
        a = text.index('/-- Every writable section'); b = text.index(']⟩]\n', text.index('def startData')) + 4
        for m, s in (('Proof.Image', text[:a] + text[b:]), ('Proof.Image_meets', (t / 'Proof/Image_meets.lean').read_text()),
                     ('Proof.Own', HEAD.replace('Image_start', 'Image_meets') + f'def startData : List Chunk := [⟨0x20000000#64, 4, [3]⟩]\ntheorem t : MeetsContractStartData image startData {C} := MeetsContract.startData (by decide +kernel) meets\n'
                      f'theorem w : CallableStartData image startData {C} := by callable_contract\nend Proof.Image\n'.replace('by callable_contract', 'by callable_contract'))):
            if m == 'Proof.Own': s = s.replace('import Lean', 'import Arm64.Prove.Refute\nimport Lean')
            o, _, _, why = core.compile_module(t, m, s, 200)
            if why: say('OWN LIST', m, 'DOES NOT COMPILE', o.strip()[:300])
        fp = core.fingerprint(t, 'Proof.Image')
        for thms in ([('Proof.Own', 'Proof.Image.t'), ('Proof.Image_meets', 'Proof.Image.meets')], [('Proof.Own', 'Proof.Image.t'), ('Proof.Own', 'Proof.Image.w'), ('Proof.Image_meets', 'Proof.Image.meets')]):
            got, o, _ = core.judge(t, 'Proof.Image', 'Proof.Contract', 'rv.contract', thms, fp)
            say('OWN LIST', json.dumps([r[:4] for r in got] if isinstance(got, list) else [got, o.strip()[:200]]))

def second():
    for elf, post, ret, want in [('SUM', 'o.ret.toNat == (x.toNat + 250) % 2 ^ 32', 'u32', 'start-data'),
                                 ('SUM', 'o.ret.toNat == (x.toNat + 251) % 2 ^ 32', 'u32', 'not proved (wrong contract)')]:
        with tempfile.TemporaryDirectory() as t:
            say('FUNCTION', elf, 'WANT', want, 'GOT', json.dumps(tool(elf, post, pathlib.Path(t), ret)))
    # one region: placed on free memory, then on start data that no code names
    for at, want in ((0x40000000, 'start-data'), (0x20000008, 'conditional')):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / 'c.lean').write_text(contract('True').replace('[x], [] => true', '[], [[_]] => true').replace('[x], [] => True', '[], [[b]] => o.ret.toNat == b.toNat + 4'))
            _, before = core.prepare(t, HERE / 'BYTE.elf', {'params': [{'kind': 'region', 'mode': 'in'}], 'returns': 'u32'}, t / 'c.lean', 'Proof.Image', 'Proof.Contract')
            row, _, _ = core.decide(t, 'Proof.Image', 'Proof.Contract', 'rv.contract', before, call=([], [bytes([9])], [at], 0x50002000, 0x60000000))
            say('REGION AT', hex(at), 'WANT', want, 'GOT', json.dumps(row))
    # forged witnesses and theorems without a witness, every loaded module named
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        say('SETUP', json.dumps(tool('GAIN', FUNCTIONS[0][1], t)))
        fp = core.fingerprint(t, 'Proof.Image')
        own = [('Proof.Image_start', 'Proof.Image.start'), ('Proof.Image_meets', 'Proof.Image.meets')]
        def judge(thms):
            got, o, _ = core.judge(t, 'Proof.Image', 'Proof.Contract', 'rv.contract', thms, fp)
            return [r[:4] for r in got] if isinstance(got, list) else [got, o.strip()[:200]]
        say('NO WITNESS', json.dumps(judge(own)))
        o, _, _, why = core.compile_module(t, 'Proof.Copy', HEAD + f'theorem t : MeetsContractStartData image startData {C} := start\nend Proof.Image\n', 120)
        say('NO WITNESS, NEW NAME', json.dumps(judge([('Proof.Copy', 'Proof.Image.t')] + own)))
        W = HEAD.replace('import Proof.Image_start', 'import Proof.Image\nimport Proof.Contract\nimport Arm64.Prove.Refute')
        for k, (what, body) in enumerate([('for another list', f'theorem t : CallableStartData image image.data {C} := by callable_contract'), ('the plain one', f'theorem t : Callable image {C} := by callable_contract'),
                ('behind a false hypothesis', f'theorem t (h : False) : CallableStartData image startData {C} := h.elim'), ('from an axiom', f'axiom ax : CallableStartData image startData {C}\ntheorem t : CallableStartData image startData {C} := ax'),
                ('CONTROL: the right one', f'theorem t : CallableStartData image startData {C} := by callable_contract')]):
            o, _, _, why = core.compile_module(t, f'Proof.Wit{k}', W + body + '\nend Proof.Image\n', 120)
            say('WITNESS', what, 'DOES NOT COMPILE ' + o[:300] if why else json.dumps(judge(own + [(f'Proof.Wit{k}', 'Proof.Image.t')])))

def suggested():
    """A possible repair of the second reader: the importer's own note is not a definition."""
    f = ROOT / 'tools/cohort/check_image.py'; s = f.read_text()
    f.write_text(s.replace("re.findall(r'\\bstartData\\b', lean_text)", "re.findall(r'\\bstartData\\b', re.sub(r'\\n-- No startData: [a-z -]+\\.\\n', '', lean_text))"))
    say('CHANGED', f.read_text() != s)
    for elf, post, want in [('LOCALS', FUNCTIONS[2][1], 'unconditional'), ('LOCALS2', FUNCTIONS[0][1], 'conditional'), ('GAIN', FUNCTIONS[0][1], 'start-data')]:
        with tempfile.TemporaryDirectory() as t:
            say('REPAIRED', elf, 'WANT', want, 'GOT', json.dumps(tool(elf, post, pathlib.Path(t))))

if 'second' in sys.argv: second(); suggested()
if 'functions' in sys.argv: functions()
if 'locals' in sys.argv: functions({'LOCALS', 'KEEP'})
if 'forged' in sys.argv: forged()
