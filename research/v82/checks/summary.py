"""Summarize the four algorithm trajectories by iteration index."""
from pathlib import Path
import argparse
import csv
from io import StringIO
root=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser()
p.add_argument("--record",action="store_true")
a=p.parse_args()
def read(stem):
    with (root/"records"/(stem+".csv")).open(encoding="ascii",newline="") as f:
        rows=[{k:float(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(rows)==10000
    for i,row in enumerate(rows):
        assert row["case"]==i//100 and row["step"]==1+i%100
    return rows
physical=read("physical")
hostile=read("hostile")
rays=read("rays")
order=read("order")
assert sum(r["off"]>1.e-12 for r in physical)==613
assert sum(r["off"]< -1.e-12 for r in physical)==1730
s=StringIO()
w=csv.writer(s,lineterminator="\n")
w.writerow("iteration spin_best spin_mean off_pos off_neg off_max off_min active_moves max_dual_gap max_dual_far min_dual_far max_phase_square max_abs_derivative_error max_comm max_order_residual max_telescope".split())
for i in range(100):
    P,H,R,O=[v[i::100] for v in (physical,hostile,rays,order)]
    row=[1+i,max(v["best"] for v in P),sum(v["best"] for v in P)/100,
        sum(v["off"]>1.e-12 for v in P),sum(v["off"]< -1.e-12 for v in P),
        max(v["off"] for v in P),min(v["off"] for v in P),sum(v["move"]>1.e-12 for v in P),
        max(v["upper"]-v["best"] for v in H),max(v["far"] for v in H),min(v["far"] for v in H),
        max(v["shared"] for v in R),max(v["residual"] for v in R),
        max(v["comm"] for v in O),max(v["error"] for v in O),max(v["telescope"] for v in O)]
    w.writerow([format(v,".12g") for v in row])
summary=root/"iteration-summary.csv"
result=s.getvalue().encode("ascii")
if a.record:
    summary.write_bytes(result)
assert summary.read_bytes()==result
print("Four sets of 100 settings at 100 iterations each verified.")
