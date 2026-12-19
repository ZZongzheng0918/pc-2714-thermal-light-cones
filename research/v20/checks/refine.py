"""Refine the largest discrepancies of the stored signed-current sweep."""
from pathlib import Path
import importlib.util, csv,sys,time
spec=importlib.util.spec_from_file_location("flow",Path(__file__).with_name("flow.py"))
flow=importlib.util.module_from_spec(spec)
spec.loader.exec_module(flow)
def main():
    src=Path(sys.argv[1])
    dest=Path(sys.argv[2])
    with src.open("r",encoding="utf8") as f:
        a=list(csv.DictReader(f))
    rows=sorted(a,key=lambda x:-float(x["error"]))[:6]
    with dest.open("x",encoding="utf8",newline="") as f:
        out=csv.writer(f,lineterminator="\n")
        out.writerow(flow.COLUMNS+["site%d"%j for j in range(1,6)])
        for d in rows:
            n,h,beta,gap,t,q,b,steps=map(float,[d[k] for k in flow.COLUMNS[:8]])
            t0=time.monotonic()
            for r in flow.evalcase(int(n),h,beta,q,int(gap),t,[int(b)],int(steps)*4):
                out.writerow(r+[""]*(5-int(b)))
                f.flush()
                print(n,h,beta,gap,t,b,"old %.4g new %.4g time %.2f"%(float(d["error"]),r[13],time.monotonic()-t0),flush=True)
if __name__=="__main__":main()
