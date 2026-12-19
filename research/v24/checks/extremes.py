"""Post hoc independent recomputation of the four most sensitive large-chain branches."""
from pathlib import Path
import sys, time, csv
r=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(r/"checks"))
import history as H
import numpy as np
with (r/"records"/"path.csv").open() as f:
    data=list(csv.DictReader(f))
rows=[x for x in data if int(x["n"])==11 and x["slot"]=="rejected"]
sel=[max(rows,key=lambda x:abs(float(x[k]))) for k in ("M2","Dc","Jc")]+[min(rows,key=lambda x:float(x["mass"]))]
cases={}
for x in sel:
    key=float(x["h"]),float(x["beta"])
    cases.setdefault(key,[]).append(x)
tic=time.monotonic()
for (h,b),vals in cases.items():
    S=H.Study(11,h,b,order=12,segs=2)
    for x in vals:
        k=x["kind"]
        t=float(x["t"])
        T=S.rotate(S.initial(k),t/2)
        Y=S.rotate(T-S.cuts[4].project(T),t/2)
        # Compare all stored response functions, also on the adjoint when available.
        for side in range(2 if k in ("probe","raise") else 1):
            obs=S.observe(Y,side)
            match=next(y for y in rows if float(y["h"])==h and float(y["beta"])==b and y["kind"]==k and float(y["t"])==t and int(y["adj"])==side)
            values=np.array([float(match[f]) for f in H.COL[-len(obs):]])
            diff=abs(obs-values)
            print(h,b,k,t,side,"seconds",round(time.monotonic()-tic,1),"max",diff.max(),"mass relative",diff[0]/values[0],flush=True)
            assert diff.max()<2.e-7 and diff[0]/values[0]<2.e-7
        # A symmetric derivative test of the stationary right-cut entropy.
        ref=S.observe(Y,0)[8]
        for step in (.0002,.0001):
            diff=(S.observe(S.rotate(Y,step),0)[7]-S.observe(S.rotate(Y,-step),0)[7])/(2*step)
            print("finite derivative error",step,abs(diff-ref),flush=True)
            assert abs(diff-ref)<1.e-5
    S.prop.cache_clear()
    H.chain.cache_clear()
print("Post hoc checks complete.",flush=True)
