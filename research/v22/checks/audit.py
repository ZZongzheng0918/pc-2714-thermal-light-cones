"""Check every recorded row and regenerate small noncommuting examples."""
import csv,math,itertools
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def read(name):
    with (ROOT/"records"/(name+".csv")).open(encoding="utf8",newline="") as f:
        for row in csv.DictReader(f):
            v={k:(float(x) if k!="mode" else x) for k,x in row.items()}
            assert all(k=="mode" or math.isfinite(x) for k,x in v.items())
            yield v
def table(name,keys,grid):
    full=set(itertools.product(*grid))
    seen=set()
    for r in read(name):
        key=tuple(r[k] for k in keys.split())
        assert key in full and key not in seen,(name,key)
        seen.add(key)
        yield r
    assert seen==full,(name,len(seen),len(full))
    print(name,len(seen),"of",len(full),"unique parameter tuples")
def close(a,b,t=1e-7):return abs(a-b)<t*max(1,abs(a),abs(b))
H=(.25,.63,1.)
B=(.71,2.,4.)
E=(.051,.113,.251)
T=(0.,.5,1.,2.,4.,6.,8.,10.,12.,16.,20.,24.,32.)
def check():
    for z in table("edge","d h eta",(range(4,12),H,(.01,.05,.1,.4))):
        assert 0<=z["near"]<=z["m2"]+1.e-9<=1+1.e-7
        assert z["gap"]>=-1.e-9 and 0<=z["xmean"]<=1+1.e-9
        assert z["eta"]*z["d"]*(z["m2"]-z["near"])<=2*z["h"]*z["xmean"]+1.e-8
        if z["d"]==11 and z["h"]==1 and z["eta"]==.05:
            assert close(z["force"],.44458160472) and close(z["near"],.72410947777)
    # Elementary upper bounds on kappa and the boundary term.
    for z in table("pressure","d h beta eta",(range(4,12),H,B,(.1,.4,1.))):
        assert z["ground_near"]>=0 and z["pressure"]<=5.225
        assert z["coercivity"]<=5.225+math.sqrt(4.42*z["h"])
        assert 0<=z["price_near"]<=1+1.e-8
        assert z["price_near"]*(.5*z["d"])**2<=z["thermal_near"]+1.e-8
        assert z["thermal_near"]<=z["thermal_raw"]+1.e-8
    for z in table("flag","d h defects eps beta",(range(4,13),H,(0,1),E+(.413,.615),B)):
        assert z["loss"]<=z["eps"]+1.e-6 and z["next_loss"]>=z["eps"]-1.e-7
        assert z["drop"]>=-1.e-8 and z["price"]<=z["ceiling"]+1.e-9
        assert z["price"]**.5+z["loss"]+1.e-7>=z["event"]**.5
        assert close(z["ceiling"],math.exp(-z["beta"]*z["drop"]))
        assert z["pivot_first"]<=z["pivot_last"]<2**z["d"]
        assert z["rank"]==2*(1+z["d"]*z["defects"])
        if z["d"]==12 and z["h"]==1 and z["eps"]==.113 and not z["defects"]:
            assert close(z["drop"],17.6454098631)
    for z in table("physical","n d h beta mode time eta p",(range(8,14),(4,6),H,B,("free","pulse"),T,(.1,.4,1.),(1,2,4,6))):
        assert z["n"]-z["l"]==7 and z["multiplicity"]>=1
        assert z["parity"] in (-1,1)
        assert 0<=z["rank"]<=2**z["d"]
        for m in ("event","P","Q","force","soft"):
            for s in ("","g_"):assert -1.e-7<=z[s+m]<=1+1.e-7
        for s in ("","g_"):
            assert z[s+"event"]*z["d"]**2<=z[s+"M2"]+1.e-7
            assert z[s+"soft"]*(.5*z["d"])**2<=z[s+"near2"]+1.e-7
            assert z[s+"force"]*(.5*z["d"])**2<=z[s+"force2"]+1.e-7
        assert close(z["ceiling"],math.exp(-z["beta"]*z["p"]*z["eta"]))
        assert z["g_P"]<=z["ceiling"]+2.e-6
        assert z["g_down"]<=z["ceiling"]*z["g_up"]+1.e-9
        if (z["n"],z["d"],z["h"],z["beta"],z["mode"],z["eta"],z["p"])==(13,6,1,4,"free",.4,4):
            guide={0:(.00175696368,2.667855542,.000270079,2.7013559e-6,511.52548599),12:(.0247905766,5.899640094,.2487091008,6.06588659,64.38631738),24:(.009825967,4.924909302,.125560213,.877835746,386.144616)}
            if z["time"] in guide:
                assert all(close(z[key],x,1.e-8) for key,x in zip(("event","M2","force2","down","up"),guide[z["time"]]))
            if z["time"]==12:assert .0941<z["down"]/z["up"]<.0943 and z["down"]>50*z["ceiling"]*z["up"]
        if z["time"]==12 and z["mode"]=="free" and z["d"]==4:assert close(z["event"],z["peak"])
    for z in table("echo","n h beta t eps",(range(8,15),H,B,(0.,2.,8.,12.,24.),E)):
        assert close(z["inside"]+z["outside"],1.)
        assert close(z["gain"],z["sender"]+z["bath"])
        assert z["event"]**.5<=z["detected"]**.5+z["loss"]+1.e-8
        assert 0<z["detected"]<=1+1.e-8 and z["loss"]<=z["eps"]+1.e-7
        assert 0<=z["price"]<=math.exp(-z["beta"]*z["drop"])+1.e-8
        assert -1.e-8<=z["return"]<=1+1.e-7
        if z["t"]==0:assert close(z["return"],1.) and abs(z["sender"])<=.00501
        if z["t"]==12:
            assert close(z["event"],z["best"])
            if z["n"]==13 and z["h"]==1 and z["beta"]==4 and z["eps"]==.051:
                assert close(z["detected"],.02450077373) and close(z["return"],.00006916147)
if __name__=="__main__":check()
