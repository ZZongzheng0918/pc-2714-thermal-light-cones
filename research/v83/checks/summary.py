"""Check all one hundred iterations, settings and cell labels with stored results."""
from pathlib import Path
import sys,csv
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,root

def raw(name):
    with (root/'records'/(name+'.csv')).open(encoding="ascii") as f:
        rows=[{k:float(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(rows)==10000
    for n,row in enumerate(rows):
        assert int(row['case'])==n//100 and row['step']==n%100+1
    return rows
D={name:raw(name) for name in ['search','slabs','entropy','chain','delays']}
cols=[]
for i in range(100):
    s,l,e,c,d=(r[i::100] for r in D.values())
    def mean(r,k):return sum(a[k] for a in r)/len(r)
    def ma(r,k):return max(abs(a[k]) for a in r)
    pos=sum(r["mixed_comm"]>1.e-12 for r in c)
    neg=sum(r["mixed_comm"]< -1.e-12 for r in c)
    cols.append([i+1,mean(s,'far'),mean(s,'upper')-mean(s,'far'),mean(s,'residual'),
          ma(l,'near'),min(x['slack'] for x in l),ma(e,'ratio_derivative'),
          ma(c,'signed_error'),ma(c,'telescope'),ma(c,'causal_error'),ma(c,'mixed_error'),
          pos,neg,100-pos-neg,mean(d,'cost'),mean(d,'gap'),min(r['lower'] for r in d),
          sum(r['cost']<0 for r in d),mean(d,'primal'),mean(d,'certificate'),mean(d,'certgap')])
expected=np.loadtxt(root/'iteration-summary.csv',delimiter=',',skiprows=1)
np.testing.assert_allclose(expected,cols,rtol=1.e-10,atol=1.e-12)
assert sum(x['upper']-x['far']<1.e-6 for x in s)==88
assert sum(x['lower']>0 for x in d)==62 and cols[-1][17]==8
assert tuple(expected[:,11:14].sum(axis=0))==(4320,5580,100)
print("Verified 5 studies, each 100 settings by 100 steps, and 100 aggregate rows.")
