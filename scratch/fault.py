import sys,pathlib
p=pathlib.Path('Arm64/Prove/Main.lean'); t=p.read_text()
a='  let h ← g.withContext <| auxThm "path" ty h\n'; assert t.count(a)==1
p.write_text(t.replace(a,'  let h := if (← get).summ then mkConst ``True.intro else h\n'+a))
