"""Audit the full numerical grids, including redundant data across two implementations."""
from pathlib import Path
from math import isfinite,log,exp,sqrt
from itertools import product
import csv
import importlib.util

base=Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def table(name,keys,grid):
    def value(x):
        if x in ("open","ring","top","optimal"):
            return x
        v=float(x)
        assert isfinite(v)
        return v
    out={}
    with (base/"records"/(name+".csv")).open(encoding="utf8",newline="") as f:
        for row in csv.DictReader(f):
            r={k:value(v) for k,v in row.items()}
            key=tuple(r[k] for k in keys.split())
            assert key not in out
            out[key]=r
    assert set(out)==set(grid),name
    print("Numeric grid",name,len(out))
    return out

def close(a,b,tol=1.e-7):
    assert abs(a-b)<tol,(a,b)
def probability(r,keys):
    for k in keys.split():
        assert -1.e-8<=r[k]<=1.+1.e-8,(k,r)

hs=(.25,.63,1.)
bs=(.71,2.,4.)
hs5=(.1,.25,.63,1.,1.25)
ratios=(0.,.125,.25,.5,1.,2.,4.)
keys="n h beta ratio"
def cgrid(m):
    return product(range(8,m+1),hs,bs,ratios)
positive=table("positive",keys,cgrid(13))
control=table("current",keys,cgrid(13))
reset=table("reset",keys,cgrid(12))
for k,r in positive.items():
    a=control[k]
    for col in "event M2 D1 D01 D001 highprob event_hi M2_hi D1_hi D01_hi D001_hi".split():
        close(a[col],r[col])
    for b,tol in ((a,.113),(r,.251)):
        n,h,beta,ratio=k
        assert b["distance"]==n-6 and b["t"]==ratio*(n-6)
        assert (b["delta"]>0)==(tol>.2 or h!=1.)
        assert 0<=b["loss"]<=tol+1.e-10
        probability(b,"p event highprob event_hi low_f low_r")
        assert sqrt(b["event"])<=sqrt(b["p"])+b["loss"]+1.e-7
        assert b["mean_r"]<=b["rms_r"]+1.e-7
        close(b["current"],sqrt(b["p"])*b["rms_r"])
        for col in ("M2","D1","D01","D001","event"):
            assert -1.e-7<=b[col+"_hi"]<=b[col]+1.e-7
        if not ratio:
            close(b["highprob"],1)
            close(b["low_r"],0)
for k,u in reset.items():
    r=positive[k]
    for col in ("t","p","event","delta","distance"):
        close(r[col],u[col],1.e-8)
    close(r["loss"],u["error"])
    assert (u["l"],u["d"])==(3,4)
    probability(u,"same lossprob eventlow eventhigh plow phigh")
    assert u["lossprob"]+u["same"]<=1+1.e-7
    for name in ("p","event"):
        close(u[name+"low"]+u[name+"high"],u[name])
        assert u[name+"low"]<=u["lossprob"]+1.e-8
        assert u[name+"high"]<=1-u["lossprob"]+1.e-8
        assert u[name+"low"]*u["gap"]-1.e-7<=u[name+"drop"]<=u["meandrop"]+1.e-7
    assert u["gap"]>0 and u["lossprob"]*u["gap"]-1.e-7<=u["meandrop"]<=u["rms"]+1.e-7
    assert -1.e-7<=u["entropy"]<=log(8)+1.e-7
    if u["t"]==0:
        close(u["same"],1.)
        close(u["meandrop"],0.)
        close(u["entropy"],0.)
channels=table("channels","n h beta t eps mode",product(range(8,15),hs,bs,(0.,2.,8.,12.,24.),(.051,.251),("optimal","top")))
for k,r in channels.items():
    n,h,beta,t,eps,mode=k
    p=r["p"]
    probability(r,"event best p error inside low high bathmass bathmax dual expgap")
    assert r["delta"]>0 and p>0 and r["error"]<=eps+1.e-7
    assert sqrt(r["event"])<=sqrt(p)+r["error"]+1.e-7
    if t==12 and mode=="optimal":
        close(r["event"],r["best"])
    close(r["inside"],r["low"]+r["high"])
    assert r["high"]<=r["bathmass"]+1.e-7
    assert p*r["bathmax"]<=exp(-beta*r["delta"]/4)+1.e-7
    assert r["bathmax"]<=r["bathmass"]+1.e-7
    close(r["slack"],r["entropy"]-beta*r["bath"]-log(p))
    assert r["slack"]>=-1.e-7
    assert r["expgap"]<=r["dual"]+1.e-7
    assert r["minentropy"]-1.e-7<=log(r["purityrank"])<=r["entropy"]+1.e-7
    assert r["entropy"]<=(n-7)*log(2)+1.e-7 and 1<=r["rank90"]<=2**(n-7)
    if t==0:
        assert abs(r["sender"])<.00501 and abs(r["entropy"])<1.e-7
levels=table("levels","n h geometry",product(range(3,15),hs5,("open","ring")))
for (n,h,geo),r in levels.items():
    assert -1.e-8<=r["gap1"]<=r["gap2"] and r["classgap"]>0
    assert 3<=r["k"]<=2**n and 3<=r["kw"]<=2**n and r["ratio"]>=0
    assert 1<=r["mult2"]<=r["mult4"]<=r["mult6"]<=2**n
    assert 0<=r["logZ4"]<=r["logZ2"]<=n*log(2)
rep=table("replica","n rows h tau",((n,m,h,x) for (n,m),h,x in product(((1,3),(1,5),(2,2),(2,3),(2,4)),hs5,(.03,.1,.27,.5,1.2))))
for r in rep.values():
    probability(r,"ratio seam even")
    close(r["ratio"],r["seam"],1.e-10)
    assert .5-1.e-10<=r["even"] and r["even"]>=r["seam"]-1.e-10
columns=table("columns","n h",product(range(3,10),(.05,.1,.2,.25)))
for r in columns.values():
    assert r["residual"]<1.e-11 and r["marked"]<.4 and .625<r["columnratio"]<=r["sumratio"]+1.e-8

profile=table("profile","n h beta zeta atten w",product(range(4,9),(.25,1.),(.71,2.),(-.19,.19),(.41,1.),(-.45,.45)))
for r in profile.values():
    assert 0<=r["residual"]<2.e-7 and r["workmgf"]>0
    assert -1.e-8<=r["logmgf"]<=r["price"]+1.e-8
    assert r["flux"]**2<=4*r["entropy"]*r["price"]/1.3**2+1.e-8

# Recompute selected rows from the Hamiltonian, with checks on all scalar columns.
def module(name):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def compare(cols,rows,ref,key):
    for row in rows:
        assert len(row)==len(cols)
        u=dict(zip(cols,row))
        r=ref[tuple(u[x] for x in key.split())]
        for a,b in u.items():
            if type(b)==str:
                assert b==r[a]
            else:
                close(b,r[a],1.e-6)
z=module("channels")
compare(z.COL,z.run(8,.63,(2.,),(0.,12.),(.051,.251)),channels,"n h beta t eps mode")
z=module("reset")
compare(z.COL,z.run(8,.25,(0.,1.),(2.,)),reset,keys)
z=module("current")
for tol,tab in ((.113,control),(.251,positive)):
    compare(z.COL,z.run(8,1.,(0.,1.),(2.,),tol),tab,keys)
z=module("levels")
compare(z.COL,[z.run(7,.25,True),z.run(8,1.,False)],levels,"n h geometry")
z=module("profile")
compare(z.COL,[z.sample(5,.25,.71,.19,.41,.45)],profile,"n h beta zeta atten w")
print("All grid tests and Hamiltonian replays passed")
