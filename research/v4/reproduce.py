"""Check file integrity and reproduce numerical tests. Use --lean in a Mathlib checkout."""
from pathlib import Path
import argparse
import hashlib
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", action="store_true", help="run lake env lean from current working directory")
parser.add_argument("--tex", action="store_true", help="build the paper twice under tmp/build")
args = parser.parse_args()
manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for row in manifest:
    expected, name = row.split("  ", 1)
    if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
        raise SystemExit("File hash mismatch for " + name)
print("Verified", len(manifest), "file checksums", flush=True)
for name in ("finite", "shells", "clipped", "one_sided", "affinity", "directional", "moments", "sectors", "walk"):
    subprocess.run([sys.executable, "-I", "-B", str(ROOT / "checks" / (name+".py"))], check=True)
if args.lean:
    for mod in ("Propagation.lean", "Tail.lean", "Moment.lean"):
        subprocess.run(["lake","env","lean",str(ROOT/"formal"/mod)],check=True)
if args.tex:
    target=ROOT/"tmp"/"build"
    target.mkdir(exist_ok=True,parents=True)
    for _ in range(2):
        subprocess.run(["pdflatex","-interaction=nonstopmode","-halt-on-error",
                        "-output-directory="+str(target),"main.tex"],cwd=ROOT/"src",check=True)
    print("Rebuilt",target/"main.pdf")
print("Auxiliary checks completed. This is not a check of the full Physics Commons theorem.")
