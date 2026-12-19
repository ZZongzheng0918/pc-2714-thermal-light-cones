"""Rebuild the numerical tables and audit all finite records. Use -I -B."""
from pathlib import Path
import csv,sys,math,statistics as st,collections
sys.path.insert(0,str(Path(__file__).resolve().parent))
import history as H
import slices,windows,bridge,certificate,refine,bands,smooth,tails,populations,heat
root=Path(__file__).resolve().parents[1]
records=root/"records"
plan={"heat":(("heatA",),heat.COL,100),
      "pop":(("popA",),populations.COL,1200),
      "tails":(("tailA",),tails.COL,300),
      "smooth":(("smoothA",),smooth.COL,900),
      "band":(("bandA",),bands.NAMES,300),
      "path":(("histA","histB","histC"),H.COL,39200),
      "slice":(("sliceA",),slices.FIELDS,8100),
      "window":(("winA",),windows.COLUMNS,400),
      "program":(("certA",),certificate.NAMES,100),
      "bridge":(("bridgeA",),bridge.COL,100),
      "fine":(("fineA","fineB"),refine.FIELDS,10)}
text={"where","kind","slot","input","piece","branch"}
def rows(name):
    folders,keys,count=plan[name]
    dest=records/(name+".csv")
    if "--merge" in sys.argv:
        files=[p for tag in folders for p in sorted((root/"tmp"/tag).glob("*.csv"))]
        assert len(files)==(10 if name=="fine" else 100),(name,len(files))
        allrows=[]
        for path in sorted(files,key=lambda p:p.name):
            with path.open(encoding="utf8") as f:
                src=csv.reader(f)
                assert next(src)==keys
                allrows.extend(src)
        assert len(allrows)==count
        records.mkdir(exist_ok=True)
        with dest.open("w",encoding="utf8",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(keys)
            w.writerows(allrows)
    with dest.open(encoding="utf8") as f:
        reader=csv.DictReader(f)
        assert reader.fieldnames==keys
        data=[{k:(v if k in text else float(v)) for k,v in r.items()} for r in reader]
    assert len(data)==count
    assert all(math.isfinite(a) for r in data for k,a in r.items() if k not in text)
    print(name,len(data),"records")
    return data
def largest(a,k):
    return max(abs(x[k]) for x in a)
def compare(a,b,keys,tol):
    assert len(a)==len(b)
    for x,y in zip(a,b):
        for k,u in zip(keys,y):
            if k in text:assert x[k]==u
            else:assert abs(x[k]-u)<tol*(1+abs(u)),(k,x[k],u)

def audit_path():
    a=rows("path")
    arr=collections.defaultdict(dict)
    groups=collections.Counter()
    for x in a:
        p=int(x["n"]),x["h"],x["beta"]
        groups[p]+=1
        assert x["t"] in H.times(p[0])
        assert x["kind"] in H.KINDS
        assert x["adj"]==0 or (x["adj"]==1 and x["kind"] in ("probe","raise"))
        k=(*p,x["kind"],x["t"],x["adj"])
        assert x["slot"] not in arr[k]
        arr[k][x["slot"]]=x
        assert x["Da"]>=x["Db"]-1.e-7 and x["Db"]>=x["Dc"]-1.e-7
        assert x["mass"]>0 and x["mass"]<=1+1.e-7
        assert min(x[t] for t in ("Dc","isolated","M2","D1","D01"))>=-1.e-7
        assert x["M2"]<=(p[0]-5)**2+1.e-6
        assert max(x["erra"],x["errb"])<1.e-8
    assert groups=={k:392 for k in H.GRID}
    assert len(arr)==5600
    for g in arr.values():
        assert set(g)==set("start middle keep reject free kept rejected".split())
        assert abs(g["keep"]["mass"]+g["reject"]["mass"]-1)<1.e-7
        for b,c in [("start","free"),("keep","kept"),("reject","rejected")]:
            assert abs(g[b]["mass"]-g[c]["mass"])<1.e-7
    print("max Gibbs reconstruction",max(largest(a,"erra"),largest(a,"errb")))
    print("min marginal eigenvalue",min(min(x[k] for k in ("mina","minb","minc")) for x in a))
    print("min branch mass",min(x["mass"] for x in a))
    for n in range(7,12):
        z=[x for x in a if x["n"]==n and x["slot"] in ("kept","free","rejected")]
        m=max(z,key=lambda x:x["M2"])
        d=max(z,key=lambda x:x["Dc"])
        print("N",n,"D",d["Dc"],d["kind"],d["slot"],"max M^2/l",m["M2"]/(n-5),
              m["kind"],m["slot"],"D1/l",largest(z,"D1")/(n-5))
    b=rows("fine")
    diff=0.
    for x in b:
        z=arr[x["n"],x["h"],x["beta"],x["kind"],x["t"],0][x["slot"]]
        diff=max(diff,max(abs(z[k]-x[k]) for k in ("M2","Dc","mass")))
    assert diff<1.e-6 and largest(b,"JerrHalf")<1.e-5
    print("refined differences",diff,largest(b,"Jerr"),largest(b,"JerrHalf"))
    print("five percent changes",*[max(abs(x[k]-x[t]) for x in b for k in other)
          for t,other in [("M2",("leftM","rightM")),("Dc",("leftD","rightD"))]])
    if "--fast" not in sys.argv:
        n,h,beta=H.GRID[11]
        same=[x for x in a if (x["n"],x["h"],x["beta"])==(n,h,beta) and x["t"]==H.times(n)[0] and x["kind"]=="raise"]
        compare(same,H.trial(n,h,beta,None,[H.times(n)[0]],["raise"]),H.COL,1.e-6)

def audit_slices():
    s=rows("slice")
    groups=collections.Counter(x["index"] for x in s)
    assert groups=={i:(105 if i<60 else 45) for i in range(100)}
    for x in s:
        assert (x["n"],x["h"],x["beta"])==H.GRID[int(x["index"])]
        assert abs(x["Fy"]-x["Fx"]-x["gain"])<1.e-9
        assert abs(x["DC1"]-x["DC0"]-x["delta"])<1.e-9
        assert abs(x["gain"]-x["delta"]-x["err"])<1.e-9
        assert abs(x["delta"]-x["Dy"]+x["Dx"]-x["tilt"])<1.e-9
        assert x["overlap"]>=0 and x["overlap"]<1+1.e-6
        assert x["Fx"]>=x["Dx"]-1.e-7 and x["Fy"]>=x["Dy"]-1.e-7
    for q in slices.QVAL:
        a=[x for x in s if x["q"]==q]
        assert len(a)==1620
        print("q",q,"max err",largest(a,"err"),"min overlap",min(x["overlap"] for x in a))
    if "--fast" not in sys.argv:
        compare([x for x in s if x["index"]==11 and x["kind"]=="raise" and x["side"]==1],
                slices.trial(11,None,short=True),slices.FIELDS,1.e-6)

def audit_windows():
    a=rows("window")
    assert len(set((x["index"],x["branch"]) for x in a))==400
    assert largest(a,"marginals")<1.e-8 and largest(a,"balance")<1.e-8
    b=[x for x in a if x["branch"]!="pure"]
    changes=[x for x in b if x["same"]*x["all"]<0 and min(abs(x["same"]),abs(x["all"]))>1.e-7]
    print("windows",largest(a,"marginals"),largest(a,"balance"),len(changes),"sign flips")
    for q in ("32","128","512"):
        assert min(x["var"+q] for x in a)>=0.
        print("variance",q,largest(a,"raw"+q),largest(a,"residual"+q),
              sum(abs(x["residual"+q])<abs(x["raw"+q]) for x in a))
    if "--fast" not in sys.argv:
        compare([x for x in a if x["index"]==34],windows.run(34),windows.COLUMNS,1.e-6)

def audit_cert():
    a=rows("program")
    b=rows("bridge")
    for i,(x,y) in enumerate(zip(a,b)):
        assert x["index"]==i==y["index"]
        assert all(x[t]==y[t] for t in certificate.NAMES[:7])
        assert 0<x["lower"]<=x["upper"]+1.e-6
        assert 1-1.e-6<=x["beta0_lower"]<=x["beta0_upper"]+1.e-6
        for f,k in [(0.,"0"),(.5,"5"),(1.,"1")]:
            assert 0<y["lo"+k]<=y["hi"+k]+1.e-6
            g=2*math.log(y["hi"+k])+(1-f)*x["beta"]*y["energy"]
            assert abs(g-y["gain"+k])<1.e-7
    gaps=[x["upper"]/x["lower"]-1 for x in a]
    print("SDP gap mean and max",st.mean(gaps),max(gaps))
    print("hybrid choices",collections.Counter(min(["gain0","gain5","gain1"],key=x.get) for x in b))
    if "--fast" not in sys.argv:
        certificate.test_gradient()
        bridge.solve(1,2,1,1.,1.35,0.,20)
        for source,keys,cases,lower,upper in [(certificate.run,certificate.NAMES,a,"lower","upper"),
                                                (bridge.run,bridge.COL,b,"lo1","hi1")]:
            r=dict(zip(keys,source(12)))
            assert r[lower]<=cases[12][upper]+1.e-6
            assert r[upper]>=cases[12][lower]-1.e-6

def audit_bands():
    b=rows("band")
    assert len(set((x["index"],x["where"]) for x in b))==300
    for x in b:
        assert (x["n"],x["h"],x["beta"])==H.GRID[int(x["index"])]
        assert x["density"]>=-1.e-7 and x["loss"]<=x["initial"]+1.e-7
        assert abs(x["emax"]-x["emin"]-x["width"])<1.e-8
        assert abs(x["loss"]-x["density"]+(x["J0"]+x["J1"]+x["J2"])/3)<1.e-8
        assert x["floor_shift"]<1.e-5
    for key in ("top","thermal","tight"):
        a=[x for x in b if x["where"]==key]
        assert len(a)==100
        print(key,"same sign",sum(x["minimum"]>1.e-7 for x in a),
              "max min",max(x["minimum"] for x in a),
              "max min/d",max(x["minimum"]/x["density"] for x in a))
    y=rows("smooth")
    values={(x["index"],x["where"]):x for x in b}
    assert len(set((x["index"],x["where"],x["scale"]) for x in y))==900
    for x in y:
        z=values[x["index"],x["where"]]
        assert all(abs(z["J"+j]-x["I"+j])<1.e-6 for j in "012")
        assert min(x[t] for t in ("order","gap","variance_margin"))>=-1.e-7
        assert abs(x["rate"]-x["width"]*x["scale"])<1.e-8
    for s in (1.,.25,.0625):
        v=[x for x in y if s==x["scale"]]
        print("rate/width",s,"maximum mean current",max(sum(x[k] for k in ("J0","J1","J2"))/3 for x in v))
    if "--fast" not in sys.argv:
        bands.run(10)
        smooth.trial(10)
        tails.trial(10)
        populations.trial(10)
    z=rows("tails")
    assert len(set((x["index"],x["where"]) for x in z))==300
    for x in z:
        h=values[x["index"],x["where"]]
        assert all(x[t]==h[t] for t in ("n","h","beta"))
        assert abs(x["rate"]-h["width"]/4)<1.e-8
        assert abs(x["current"])/x["rate"]<=x["sd"]+1.e-7
        assert 0<=2*x["half_l1"]<=x["sd"]+1.e-7
        assert x["comm"]>1.e-4 and x["margin"]>=-1.e-7
        assert 0<=x["positive"]+x["negative"]<=1.+1.e-8
    print("passive minima",*[min(x[k] for x in z) for k in ("comm","margin","positive","negative")])

    p=rows("pop")
    links={(x["index"],x["where"]):x for x in z}
    assert len(set((x["index"],x["where"],x["size"]) for x in p))==1200
    for x in p:
        match=links[x["index"],x["where"]]
        assert all(abs(x[k]-match[k])<1.e-6 for k in ("n","h","beta","rate","current"))
        assert x["bins"]*x["size"]==8
        assert abs(x["current"]-x["pop"]-x["internal"]-x["remainder"])<1.e-8
        assert abs(x["current"]-x["measured"]-x["delta"])<1.e-8
        assert abs(x["measured"]-x["crossing"]-x["internal_error"])<1.e-8
        assert x["check"]<1.e-8 and abs(x["internal_error"])<=4*x["width"]+1.e-7
        assert abs(x["delta"])<=x["rate"]*(math.log(4*x["bins"])+x["beta"]*x["width"])+1.e-7
        assert abs(x["remainder"])<=3*x["rate"]*math.log(2*x["bins"])+1.e-7
        assert abs(x["internal"])<=x["rate"]*(x["cost"]+math.log(2))+1.e-7
        assert abs(x["pop"])<=x["rate"]*(x["kl"]+math.log(x["bins"]))+1.e-7
    print("direct residual",largest(p,"check"),"range errors",
          *[max(abs(x[k]-x["current"]) for x in p) for k in ("range1","range2","range3")])
    for k in (1,2,4,8):
        r=[x for x in p if x["size"]==k]
        assert len(r)==300
        print("levels per bin",k,"opposite signs",sum(x["pop"]*x["internal"]<0 and
                 min(abs(x["pop"]),abs(x["internal"]))>1.e-7 for x in r))
    y=rows("heat")
    for i,x in enumerate(y):
        assert x["index"]==i and (x["n"],x["h"],x["beta"])==H.GRID[i]
        assert 0<x["lower"]<=x["variance"]+1.e-8
        assert abs(x["avg"])+abs(x["residual"])<1.e-7
        assert abs(x["covariance"]**2-x["norm"]*x["lower"])<1.e-8
    print("heat minima and residual",min(x["lower"] for x in y),
          min(x["variance"] for x in y),largest(y,"residual"))
    if "--fast" not in sys.argv:compare([y[12]],[heat.trial(12)],heat.COL,1.e-6)
if __name__=="__main__":
    if "--extras" not in sys.argv:audit_path()
    audit_windows()
    audit_cert()
    audit_bands()
    if "--extras" not in sys.argv:audit_slices()
    print("Requested numerical audits passed.")
