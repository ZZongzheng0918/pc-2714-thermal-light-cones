"""Check all paired indices and rebuild the 100-step aggregate table."""
from pathlib import Path
import csv, sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, root, argparse
p=argparse.ArgumentParser()
p.add_argument("--record",action="store_true")
args=p.parse_args()

def data(name):
    with (root/"records"/(name+".csv")).open(encoding="ascii") as f:
        rows=[{k:float(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(rows)==10000
    for i,x in enumerate(rows):
        assert x["case"]==i//100 and x["step"]==i%100
    return rows
models=[data(f) for f in ("thermal","transport","paths","search","variance")]
cols=("round current_error high_min high_max pressure_change_min pressure_change_max "
      "mean_log_tree_gain candidate_count accepted_count dense_error mean_power "
      "min_svd_ratio variance_error min_binary_slack mean_signed_eight").split()
out=[]
for step in range(100):
    t,m,p,s,v=[x[step::100] for x in models]
    def low(z,key):return min(q[key] for q in z)
    def mean(z,key):return sum(q[key] for q in z)/len(z)
    def peak(z,key):return max(q[key] for q in z)
    out.append([step+1,peak(t,"current_error"),low(t,"signed_high"),peak(t,"signed_high"),
                low(m,"signed_change"),peak(m,"signed_change"),
                mean(p,"gain"),sum(x["candidates"] for x in p),sum(x["accepted"] for x in p),
                peak(p,"dense_error"),mean(s,"value"),low(s,"saturation"),
                peak(v,"matrix_error"),low(v,"binary_slack"),mean(v,"signed8")])
    assert out[-1][13]>0
    if step:
        for i in [6,10,11]:
            assert out[-1][i]>=out[-2][i]-1.e-10
assert out[-1][11]>.99 and low(p,"gain")>0
assert min(x[2] for x in out)<0<max(x[3] for x in out)
assert sum(x[7] for x in out)==111685
assert sum(x[8] for x in out)==3379
file=root/"iteration-summary.csv"
if args.record:
    with file.open("w",encoding="ascii",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(cols)
        w.writerows([[format(x,".13g") for x in row] for row in out])
assert file.read_text().splitlines()[0]==",".join(cols)
np.testing.assert_allclose(out,np.loadtxt(file,delimiter=",",skiprows=1),atol=1.e-7,rtol=1.e-6)
print("Five studies, each 100 settings by 100 steps. Verified 100 aggregate rows.")
print("Final",out[-1])
