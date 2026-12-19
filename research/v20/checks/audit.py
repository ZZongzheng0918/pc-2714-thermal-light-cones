"""Cross-check stored sample schedules, physical inequalities and printed examples."""
from pathlib import Path
import csv,math,importlib.util
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
root=Path(__file__).resolve().parents[1]/"records"

def read(name):
    with (root/(name+".csv")).open("r",encoding="utf8",newline="") as f:
        for line in csv.DictReader(f):
            assert None not in line and None not in line.values()
            d={k:float(v) if k!="protocol" else v for k,v in line.items() if v!=""}
            assert all(k=="protocol" or math.isfinite(v) for k,v in d.items())
            yield d
def key(r,names):
    return tuple(r[t] for t in names.split())
def check():
    assert __debug__, "Run without -O."
    rows=list(read("sweep"))
    saved={}
    idx=0
    for jobs,(n,h,beta,grid) in enumerate(sp.schedule(),1):
        for t in grid:
            for protocol in ("free","pulse"):
                for gap in (1,2,3):
                    if n-4-gap<2: continue
                    a=rows[idx]
                    idx+=1
                    k=(n,h,beta,gap,t,protocol)
                    assert key(a,"n field beta gap t protocol")==k
                    low,high=a["minimum"],a["maximum"]
                    assert -1.e-9<=low<=high<=1.+1.e-9
                    for fld in ("avg","hot","top2","zpair"):
                        assert low-1.e-9<=a[fld]<=high+1.e-9
                    assert a["top2"]<=a["hot"]+1.e-9
                    assert 0<=a["top2_gibbs"]<=a["hot_gibbs"]+1.e-12<=1.+1.e-10
                    if t==0:assert high-low<2.e-10
                    if k in saved: assert abs(saved[k]["maximum"]-high)<1.e-9
                    saved[k]=a
        if idx==len(rows):break
    assert idx==len(rows)
    print("Spectrum jobs",jobs,"rows",idx,"unique settings",len(saved))
    for beta,expect in ((.15,(.075622,.446026,.442439,.0578)),
                        (.71,(.013298,.272949,.246586,.00129)),
                        (2.,(.005655,.176822,.121521,2.13e-8)),
                        (4.,(.005862,.156118,.097598,3.49e-16))):
        a=saved[12,.63,beta,2,12.,"free"]
        for field,x in zip(("avg","maximum","hot","hot_gibbs"),expect):
            if field=="hot_gibbs": assert abs(a[field]-x)<.005*x
            else: assert abs(a[field]-x)<.51e-6
    bands=list(read("energy"))
    assert len(bands)==1440
    idxs={}
    for a in bands:
        k=key(a,"n h beta gap t protocol")
        if k in saved:
            assert abs(a["maximum"]-saved[k]["maximum"])<2.e-9
        assert abs(a["parity"])==1 and a["rank"]>=1 and 0<=a["weight"]<=1.+1.e-10
        assert -1.e-9<=a["band"]<=a["maximum"]+1.e-9<=a["tilted"]+2.e-9
        assert a["maximum"]<=(2*a["r"]+1)*a["band"]+a["tail_fro"]+1.e-9
        idxs.setdefault(k,set()).add(a["delta"])
    assert len(idxs)==480 and all(v=={1.,.125,.01} for v in idxs.values())
    print("Parity and energy windows",len(bands),"settings",len(idxs))
    data=list(read("flow"))
    fine=list(read("refine"))
    assert len(data)==288 and len(fine)==6
    pars="n h beta gap time q b"
    assert len({key(a,pars) for a in data})==len(data)
    cache={k:v["maximum"] for k,v in saved.items()}
    # The current sweep also has n=8,9 at beta=2, absent from the main grid.
    for a in data+fine:
        s=key(a,"n h beta gap time")
        if s+("free",) not in cache:
            n,h,beta,gap,t=s
            assert n in (8,9) and beta==2.
            row=next(sp.run(int(n),h,beta,[t],gaps=[int(gap)]))
            cache[s+("free",)]=row[sp.COLUMNS.index("maximum")]
        assert abs(cache[s+("free",)]-a["maxG"])<2.e-9
        assert abs(a["transverse"]-sum(a["site%d"%j] for j in range(1,int(a["b"])+1)))<1.e-10
        assert abs(a["transverse"])<=a["abs_sum"]+1.e-10
        assert abs(abs(a["delta"]-a["transverse"]-a["deep"])-a["error"])<1.e-10
        if s==(10,.25,.71,1,8.) and a["b"]==5:
            assert abs(a["delta"]-.07706)<5.e-6 and abs(a["abs_sum"]-.47272)<5.e-6
    for a,b in zip(sorted(data,key=lambda x:-x["error"]),fine):
        assert key(a,pars)==key(b,pars) and b["steps"]==4*a["steps"]
        assert b["error"]<a["error"]
    e1=max(a["error"] for a in data)
    e2=max(a["error"] for a in fine)
    assert e1<1.49e-6 and e2<1.6e-9
    print("Current rows",len(data),"maximum absolute residual",e1,"six refined cases",e2)
    a=list(read("pinch"))
    assert len(a)==1728 and len({key(d,"n l h beta time advance") for d in a})==1728
    for r in a:
        assert r["energy"]>=-1.e-9 and r["positive"]>=0.
        assert r["full"]<=r["frozen"]+r["positive"]+1.e-9
        if r["time"]==0.: assert r["positive"]<1.e-8
        if key(r,"n h beta time")== (10,1.,4.,16.):
            i=int(r["advance"])
            vals=[(1.27791,16.77715,16.41113),(1.19324,6.71806,6.22680),
                  (1.15635,3.31017,2.64213),(1.08152,2.03044,1.28312)]
            assert max(abs(x-y) for x,y in zip(key(r,"energy input frozen full positive"),
                    (3.96348,1.07033,*vals[i])))<5.01e-6
    print("Pinching rows",len(a),"tabulated examples and norm inequalities verified")
if __name__=="__main__":check()
