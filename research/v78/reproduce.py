"""Verify the standalone supplement and repeat the finite calculations."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without Python optimization")
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--lean",action="store_true",help="Compile the supplement with Lean and Mathlib on the search path")
p.add_argument("--tex",action="store_true",help="Rebuild the PDF under tmp/rebuild")
p.add_argument("--skip-numeric",action="store_true",help="Skip finite computations")
a=p.parse_args()
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
entries=(root/"SHA256SUMS").read_text(encoding="utf8").splitlines()
names=set()
for line in entries:
    h,name=line.split("  ",1)
    assert name not in names and digest(root/name)==h,name
    names.add(name)
assert len(names)==27
d=root/"formal"
src=d/"Pair78.lean"
lean=src.read_text(encoding="utf8")
assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",lean)
ths=re.findall(r"^theorem (\w+)",lean,re.M)
assert len(ths)==len(set(ths))==23
def audit(lines):
    assert len(lines)==len(ths),lines
    for line,name in zip(lines,ths):
        if line=="'Joint78."+name+"' does not depend on any axioms":
            continue
        prefix="'Joint78."+name+"' depends on axioms: ["
        assert line.startswith(prefix) and line.endswith("]"),line
        assert set(line[len(prefix):-1].split(", "))<={"propext","Classical.choice","Quot.sound"}
record=(d/(src.name+".log")).read_text(encoding="utf8").splitlines()
assert record[0]==digest(src)+"  "+src.name
assert record[1].startswith("Lean (version 4.35.0,")
audit(record[2:])
print("27 files verified and 23 recorded auxiliary Lean statements audited.",flush=True)
if a.lean:
    fresh=subprocess.check_output(["lean","-j4",src.name],cwd=d,stderr=subprocess.STDOUT)
    audit(fresh.decode("utf8").splitlines())
    print("Fresh Lean compilation passed.")
if not a.skip_numeric:
    for script in ["conditional.py","locality.py","observations.py","patterns.py","reconstruct.py","sparse.py","verify.py"]:
        subprocess.run([sys.executable,"-I","-B",str(root/"checks"/script)],check=True)
if a.tex:
    target=root/"tmp"/"rebuild"
    target.mkdir(exist_ok=True,parents=True)
    (target/"main.tex").write_bytes((root/"src"/"main.tex").read_bytes())
    for _ in range(3):
        subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error","main.tex"],
                       cwd=target,check=True)
print("Requested checks passed. The registered theorem remains open.")
