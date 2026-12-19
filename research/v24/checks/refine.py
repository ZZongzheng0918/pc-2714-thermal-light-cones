"""Refine the transport and check the instantaneous signed derivatives."""
import sys,csv
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import history as H
import numpy as np

PLAN=[(7,.8,.31,"raise",5.),(7,1.,1.35,"raise",5.),
      (8,.8,.31,"raise",7.5),(8,1.,1.35,"raise",5.25),
      (9,.55,.31,"raise",10.),(9,1.,1.35,"top",7.),
      (10,.55,.31,"raise",12.5),(10,1.,1.35,"mixed",8.75),
      (11,.55,1.35,"raise",15.),(11,1.,1.35,"probe",4.5)]
def endpoint(S,k,t,slot):
    F=S.rotate(S.initial(k),t*.5)
    if slot=="rejected":
        F=F-S.cuts[4].project(F)
    return S.rotate(F,t*.5)

FIELDS="n h beta kind t slot mass Dc M2 Jerr JerrHalf leftD rightD leftM rightM".split()
def result(i):
    n,h,b,k,t=PLAN[i]
    slot="free" if i==5 else "rejected"
    S=H.Study(n,h,b,order=10,segs=2)
    Y=endpoint(S,k,t,slot)
    data=S.observe(Y)
    def diff(dt):
        d=(S.observe(S.rotate(Y,dt))-S.observe(S.rotate(Y,-dt)))/(2*dt)
        return np.max(abs(d[[1,4,7]]-data[[2,5,8]]))
    left,right=(S.observe(endpoint(S,k,t*r,slot)) for r in (.95,1.05))
    row=[n,h,b,k,t,slot,data[0],data[7],data[11],diff(.0002),diff(.0001),
         left[7],right[7],left[11],right[11]]
    assert row[10]<1.e-5
    S.prop.cache_clear()
    H.chain.cache_clear()
    return row

if __name__=="__main__":
    if len(sys.argv)==1:
        print(result(0))
    else:
        for i in range(int(sys.argv[2]),int(sys.argv[3])):
            row=result(i)
            print(i,row[9:11],flush=True)
            with (Path(sys.argv[1])/("refine%03d.csv"%i)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(FIELDS)
                w.writerow(row)
