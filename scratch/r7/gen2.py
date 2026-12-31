exec(open(__import__('pathlib').Path(__file__).parent/'gen.py').read().split("A=[IN,U]")[0])
B={"kind":"u8"}
c('l_pages','paint_pages',[IO,B,B],'void','  | [k, _], [p] => decide (k.toNat ≤ 3) && decide (512 * 2 ^ k.toNat ≤ p.length)',"  | [k, v], [p], [q] => let n := 512 * 2 ^ k.toNat; q == List.replicate n (v.setWidth 8) ++ p.drop n",'[0, 1], [List.replicate 512 0]')
c('l_300','paint_300',[IO,B],'void','  | [_], [p] => decide (300 ≤ p.length)',"  | [v], [p], [q] => q == List.replicate 300 (v.setWidth 8) ++ p.drop 300",'[1], [List.replicate 300 0]')
