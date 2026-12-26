"""Validate the repository and execute all supplementary finite checks."""
import hashlib, os, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent
os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONIOENCODING="utf-8")
for line in (root/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
    expected, filename = line.split("  ", 1)
    if hashlib.sha256((root/filename).read_bytes()).hexdigest() != expected:
        raise SystemExit("Hash mismatch " + filename)
for ver in ("v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31","v32","v33","v34","v35","v36","v37","v38","v39","v40","v41","v42","v43","v44","v45","v46","v47","v48","v49","v50","v51","v52","v53","v54","v55","v56","v57","v58","v59","v60","v61","v62","v63","v64","v65","v66","v67","v68","v69","v70","v71","v72","v73","v74","v75","v76","v77","v78","v79","v80","v81","v82","v83","v84","v85","v86"):
    folder=root/"research"/ver
    subprocess.run([sys.executable,"-I","-B",str(folder/"reproduce.py")],cwd=folder,check=True)
for script in ("examples.py", "transport_checks.py"):
    subprocess.run([sys.executable, "-I", "-B", str(root/"formal"/script)], cwd=root/"formal", check=True)
print("All auxiliary checks passed. The registered theorem is not verified.")
