"""Recompute every table in an independent directory. No source data are overwritten."""
import subprocess,sys
from pathlib import Path
import shutil,hashlib
src=Path(__file__).resolve().parent
out=src.parent/"tmp"/"fresh"
out.mkdir(exist_ok=False,parents=True)
def call(script,*args):
    return subprocess.run([sys.executable,"-I","-B",str(out/"checks"/script),*args],cwd=out,check=True)
(out/"checks").mkdir()
for p in src.glob("*.py"):
    shutil.copyfile(p,out/"checks"/p.name)
for folder,script in [("histA","history"),("sliceA","slices"),("winA","windows"),
                      ("fineA","refine"),("certA","certificate"),("bridgeA","bridge"),
                      ("bandA","bands"),("smoothA","smooth"),("tailA","tails"),
                      ("popA","populations"),("heatA","heat")]:
    dest=out/"tmp"/folder
    dest.mkdir(parents=True)
    call(script+".py",str(dest),"0","10" if folder=="fineA" else "100")
call("audit.py","--merge")
for f in sorted((out/"records").glob("*.csv")):
    original=src.parent/"records"/f.name
    # Floating-point results and optimizer paths may depend on BLAS and hardware.
    print(f.name,hashlib.sha256(f.read_bytes()).hexdigest(),"same bytes",f.read_bytes()==original.read_bytes())
