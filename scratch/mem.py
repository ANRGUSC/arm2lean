import os,time,pathlib
while True:
    s=0
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                if pathlib.Path('/proc',d,'comm').read_text().strip()=='lean': s+=int(pathlib.Path('/proc',d,'statm').read_text().split()[1])*4//1024
            except Exception: pass
    print(int(time.monotonic()*1000),s,flush=True); time.sleep(0.5)
