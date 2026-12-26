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
models=[data(f) for f in ("convex","haar","prefix","order","broad")]
cols=("round mean_power mean_uniform max_grid_residual positive_continuous "
      "haar_max prefix_current_error prefix_raise_min prefix_raise_max "
      "nn_slack exponential_inverse_error").split()
out=[]
for step in range(100):
    c,h,p,o,b=[x[step::100] for x in models]
    def mean(z,key):return sum(q[key] for q in z)/100
    def peak(z,key):return max(abs(q[key]) for q in z)
    out.append([step+1,mean(c,"power"),mean(c,"uniform"),peak(c,"residual"),
                sum(q["lower_cont"]>1.e-9 for q in c),peak(h,"pairing"),
                peak(p,"current_error"),min(q["signed_high"] for q in p),
                max(q["signed_high"] for q in p),min(q["slack"] for q in o),
                peak(b,"adjoint_error")])
    if step>0:
        assert out[-1][1]<=out[-2][1]+1.e-10
        assert out[-1][5]>=out[-2][5]-1.e-10
assert all(q["power"]<q["uniform"]-1.e-10 for q in c)
assert out[-1][3]<.049 and out[-1][4]==24 and out[-1][5]<6.08
assert min(x[7] for x in out)<0<max(x[8] for x in out)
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
