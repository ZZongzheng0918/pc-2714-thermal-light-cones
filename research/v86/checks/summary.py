"""Read back the six tables and compute one row per parameter setting."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,root,argparse
p=argparse.ArgumentParser()
p.add_argument("--record",action="store_true")
def read(f):
    a=np.genfromtxt(root/"records"/(f+".csv"),delimiter=",",names=True,encoding="ascii")
    a=a.reshape(100,100)
    assert (a["case"]==np.arange(100)[:,None]).all()
    assert (a["step"]==np.arange(100)).all()
    return a
c,f,q,d,h,r=map(read,["current","fresh","pressure","displace","delay","modes"])
assert (np.diff(c["value"],axis=1)>=-1.e-9).all()
assert (np.diff(f["fresh_sq"],axis=1)>=-1.e-9).all()
z=f[:,-1]
v=c[:,-1]
def peak(a,name):
    return abs(a[name]).max(axis=1)
def neg(a):
    return (a.min(axis=1)<0)&(a.max(axis=1)>0)
out=dict(case=v["case"],current=v["value"],current_ratio=v["saturation"],
         current_error=peak(c,"spectral_error"),lag_error=peak(c,"lag_error"),
         fresh_sq=z["fresh_sq"],fresh_ratio=z["fraction"],
         fresh_opposed=z["fresh_current"]*z["inherited_current"]<0,
         sld_error=peak(f,"sld_error"),split_error=peak(f,"split_error"),
         common=q["common"][:,0],log_gap=q["log_gap"][:,0],
         first_both=neg(q["first"]),last_both=neg(q["last"]),
         pressure_error=peak(q,"sign_error"),amp_error=peak(q,"amp_error"),
         displacement=d["rotated_displacement"][:,0],quadrature_error=peak(d,"quadrature_error"),
         source_disp=peak(d,"source_displacement"),coefficient_error=peak(d,"coefficient_error"))
path=root/"iteration-summary.csv"
assert (np.diff(h['ratio'],axis=1)>=-1.e-9).all()
out.update(delay_ratio=h['ratio'][:,-1],relative_bound=h['optimum'][:,0]/h['cap'][:,0],
           primitive_error=peak(h,'primitive_error'),boundary=peak(h,'boundary_removed'))
out.update(mode_error=peak(r,'split_error'),derivative_error=peak(r,'derivative_error'),
           opposed_modes=r['absolute_low'][:,-1]>abs(r['signed_low'][:,-1])+1.e-8)
table=np.column_stack(list(out.values()))
if p.parse_args().record:
    np.savetxt(path,table,delimiter=",",header=",".join(out),comments="",fmt="%.13g")
assert path.read_text().splitlines()[0]==",".join(out)
np.testing.assert_allclose(table,np.loadtxt(path,delimiter=",",skiprows=1),atol=2.e-10,rtol=1.e-9)
for k,x in out.items():
    print(k,int(x.sum()) if x.dtype==bool else "%.6g .. %.6g"%(x.min(),x.max()))
print("Six tables audited. Each has 100 parameter settings and 100 samples per setting.")
