"""Check saved schedules, conservation identities and tabulated examples."""
from pathlib import Path
import math,csv,itertools,importlib.util
root=Path(__file__).resolve().parents[1]
def module(name):
    spec=importlib.util.spec_from_file_location(name,root/"checks"/(name+".py"))
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
def rows(name):
    with (root/"records"/(name+".csv")).open("r",encoding="utf8",newline="") as f:
        for a in csv.DictReader(f):
            assert None not in a and None not in a.values()
            r={k:v if k in ("protocol","marks") else float(v) for k,v in a.items()}
            assert all(isinstance(v,str) or math.isfinite(v) for v in r.values())
            yield r
def key(r,fields):
    return tuple(r[k] for k in fields.split())
def audit():
    assert __debug__
    q=list(rows("quench"))
    assert len(q)==2880
    qjobs=list(module("quench").schedule())
    assert len(qjobs)==180
    maxdiff=0.
    for k,z in enumerate(qjobs):
        group=q[k*16:(k+1)*16]
        assert [r["t"] for r in group]==[0.,.125,.25,.5,1.,2.,3.,4.,6.,8.,10.,12.,16.,20.,24.,32.]
        for r in group:
            assert key(r,"n h beta gap width protocol")==z
            maxdiff=max(maxdiff,abs(r["sigmaH"]-group[0]["sigmaH"]))
            assert r["prob"]>=0. and r["M2"]>=16*r["prob"]-1.e-8
            assert abs(r["sigmaF"]**2-r["sigmaL"]**2-r["sigmaR"]**2-2*r["cross"])<1.e-8
            assert abs(r["M2"]-4-r["offdiag"])<1.e-8
            if r["protocol"]=="free" and r["t"]==12.:
                assert abs(r["prob"]-r["peak"])<1.e-9
            if z==(12,.63,4.,2,.01,"free") and r["t"]==12.:
                x=key(r,"prob sigmaH sigmaF sigmaL sigmaR cross M2")
                y=(.100500,1.013415,1.355593,4.940922,5.189443,-24.752698,4.174626)
                assert max(abs(a-b) for a,b in zip(x,y))<5.1e-7
    assert maxdiff<2.e-10
    print("Quench rows",len(q),"maximum deviation from first rms",maxdiff)
    a=list(rows("exterior"))
    assert len(a)==324
    for r,k in zip(a,itertools.product((.25,.63,1.),(.4,.9,2.),(.25,1.,2.),(0,1,3),(0,1),(-1,1))):
        assert key(r,"h beta t j reset sign")==k
        assert r["cost"]<=2*math.exp(r["beta"]*(r["j"]+1))+1.e-7
        assert abs(r["pair"]-4*r["joint"])<1.e-8
        assert r["joint"]<=r["prob"]+1.e-9
        assert math.sqrt(max(0.,r["joint"]))<=math.sqrt(max(0.,r["after_band"]))+r["tail"]+1.e-9
    print("Exterior order checks",len(a))
    a=list(rows("readout"))
    assert len(a)==324
    for r,k in zip(a,itertools.product((7,8,9),(.25,.63,1.),(.71,2.,4.),(0,-1),(0.,.5,2.,4.,8.,12.))):
        assert key(r,"n h beta index t")==k
        assert r["weighted_max"]<=r["upper"]+1.e-9
        assert r["risk"]<=r["affinity_bound"]+1.e-7
        assert r["pinched"]<=r["mark"]+.05+1.e-9
    print("Readout, affinity and pinching",len(a))
    m=list(rows("moving"))
    jobs=list(module("moving").schedule())
    assert len(m)==2592 and len(jobs)==432
    for ix,k in enumerate(jobs):
        for j in range(3):
            x,y=m[6*ix+2*j:6*ix+2*j+2]
            assert (x["marks"],y["marks"])==("fixed","moving")
            for r in (x,y):
                assert key(r,"n h beta t steps reverse source")==k and r["band"]==j
                assert r["paths"]==(3 if r==x else 15)
                assert r["cost"]<=r["paths"]*math.exp(r["beta"]*(j+1))+1.e-7
                assert r["joint"]<=r["prob"]+1.e-9 and r["joint"]<=r["mass"]+1.e-9
                assert 16*r["joint"]<=r["pair_inside"]+1.e-9<=r["pair"]+2.e-9
            assert x["joint"]<=y["joint"]+1.e-5 and x["mass"]<=y["mass"]+1.e-5
    print("Moving and fixed marks",len(m))
    f=list(rows("frequency"))
    assert len(f)==72
    for ix,(d,h) in enumerate(itertools.product(range(4,12),(.25,.63,1.))):
        for r,eta in zip(f[ix*3:ix*3+3],(d**(-.4),.1,.01)):
            assert key(r,"d h")== (d,h) and abs(r["eta"]-eta)<1.e-12
            assert r["force_residual"]<2.e-9 and r["comm_residual"]<1.e-9
            assert abs(r["K"]-2.6829745145)<1.e-9
            assert r["top"]<=d+1.e-8 and 0<=r["overlap"]<=1+1.e-9
            assert r["filtered"]<=r["elastic"]+r["down"]+1.e-8
            if d==11 and h==.63 and eta==.1:
                assert max(abs(v-w) for v,w in zip(key(r,"top elastic down"),(10.49834,5.24756,1.08770)))<5.1e-6
    assert any(k["n"]==12 and k["h"]==1 and k["beta"]==4 and k["t"]==1
               and not k["reverse"] and k["source"]==-1 and k["band"]==1
               and k["marks"]=="moving" and abs(k["cost"]-1243.0036212)<1.e-4 for k in m)
    print("One-sided response and transverse force",len(f))
    rungs=list(rows("ladder"))
    assert len(rungs)==2250
    ref={key(r,"n h beta t"):r for r in q if r["protocol"]=="free" and r["width"]==.01}
    for r,k in zip(rungs,itertools.product(range(8,13),(.25,.63,1.),(.71,2.,4.),(0.,2.,8.,12.,24.),(.01,.1,.4,1.,2.),(-1,1))):
        assert key(r,"n h beta t eta sign")==k
        z=ref[k[:4]]
        for name in ("M2","prob","parity","rank","window","peak"):
            assert abs(r[name]-z[name])<1.e-7
        assert abs(r["elastic2"]+r["down2"]+r["up2"]+r["interference"]-r["M2"])<1.e-8
        assert abs(r["p1"]-r["down2" if r["sign"]==-1 else "up2"])<1.e-9
        v=[1.]+[r["p"+str(j)] for j in range(1,7)]
        for j in range(1,6):
            assert v[j]**2<=v[j-1]*(v[j+1]+r["defect"]*v[j])+1.e-7
        if k==(12,.63,4.,12.,.4,-1):
            assert abs(r["interference"]-.6153697757)<1.e-8
    print("Directed ladders on the real quench",len(rungs),"total",len(q)+len(a)+len(m)+len(f)+len(rungs)+324)
if __name__=="__main__":audit()
