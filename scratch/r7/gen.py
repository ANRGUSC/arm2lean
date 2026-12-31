import json,pathlib
D=pathlib.Path(__file__).parent
IN={"kind":"region","mode":"in"};IO={"kind":"region","mode":"inout"};U={"kind":"u64"}
def c(name,fn,params,ret,pre,post,wit):
    (D/f'{name}.json').write_text(json.dumps({"params":params,"returns":ret}))
    (D/f'{name}.fn').write_text(fn)
    (D/f'{name}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars, i.regions with
{pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
{post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{wit}⟩, by decide⟩
end {name}
''')
A=[IN,U]; W='[2], [[5, 0]]'
def pre(x): return f'  | [n], [s] => decide (s.length = n.toNat) && {x}'
def post(x): return f"  | [n], [s], [s'] => s' == s && {x}"
Z='decide (s.idxOf 0 < s.length)'; R='decide (o.ret.toNat = n.toNat - s.idxOf 0)'
c('p_zero','rest_from_zero',A,'u64',pre(Z),post(R),W)
c('p_semi','rest_from_semi',A,'u64',pre('decide (s.idxOf 0x3B < s.length)'),post('decide (o.ret.toNat = n.toNat - s.idxOf 0x3B)'),'[2], [[5, 0x3B]]')
T='  | [], [s] => decide (s.idxOf 0 < s.length)'
c('p_tag','tag_name',[IO],'void',T,"  | [], [s], [q] => q == (s.take (s.idxOf 0)).map (fun b => b ||| 0x80) ++ s.drop (s.idxOf 0)",'[], [[5, 0]]')
c('p_n32','narrow32',[IN],'u32','  | [], [s] => decide (s.idxOf 0 < s.length) && decide (s.length ≤ 100000)',"  | [], [s], [s'] => s' == s && decide (o.ret.toNat = s.idxOf 0)",'[], [[5, 0]]')
# wrong ones
c('n_noterm','rest_from_zero',A,'u64',pre('decide (1 ≤ s.length)'),post(R),W)
c('n_weakterm','rest_from_zero',A,'u64',pre('decide (s.idxOf 0 ≤ s.length)'),post(R),W)
c('n_past','scan_from_one',A,'u64',pre(Z),"  | [_], [s], [s'] => s' == s",W)
c('n_smear','smear',[IO],'void',T,"  | [], [s], [q] => decide (q.length = s.length)",'[], [[5, 0]]')
c('n_far','rest_from_zero',A,'u64',pre(Z),post('decide (o.ret.toNat = if s.idxOf 0 = 70003 then 0 else n.toNat - s.idxOf 0)'),W)
c('n_other','rest_from_semi',A,'u64',pre(Z),"  | [_], [s], [s'] => s' == s",W)
c('n_wrap8','narrow8',[IN],'u32',T,"  | [], [s], [s'] => s' == s",'[], [[5, 0]]')
c('n_wrap32','narrow32',[IN],'u32',T,"  | [], [s], [s'] => s' == s",'[], [[5, 0]]')
c('n_twos','by_twos',A,'u64',pre(Z),"  | [_], [s], [s'] => s' == s",W)
c('n_tag','tag_name',[IO],'void',T,"  | [], [s], [q] => q == s.map (fun b => b ||| 0x80)",'[], [[5, 0]]')
