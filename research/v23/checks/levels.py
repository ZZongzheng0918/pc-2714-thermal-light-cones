"""All initial Ky Fan sums of excitation energies, open chain and cyclic comparison.
One thread, real parity blocks. The ratio includes all levels, with multiplicity.
"""
import os,sys,itertools,csv,time
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[name]="1"
from pathlib import Path
import numpy as np
from scipy.linalg import eigvalsh

def data(n,ring):
    z=1.-2.*((np.arange(1<<n)[:,None]>>np.arange(n))%2)
    D=np.zeros(len(z))
    for k in range(1,n):
        r=min(k,n-k) if ring else k
        D+=np.sum(1-z[:,k:]*z[:,:-k],axis=1)*r**(-2.5)
    N=np.sum(z[:,1:]!=z[:,:-1],axis=1)+int(ring)*(z[:,0]!=z[:,-1])
    return D,N
def levels(D,n,h):
    m=1<<(n-1)
    x=np.arange(m)
    w=[]
    for sign in (1,-1):
        A=np.diag(D[:m])
        for i in range(n-1):
            A[x,x^(1<<i)]-=h
        A[x,m-1-x]-=h*sign
        w.append(eigvalsh(A,overwrite_a=True,check_finite=False,driver='evd'))
        del A
    w=np.sort(np.concatenate(w))
    assert abs(w.sum()-D.sum())<=1.e-7
    assert abs(np.sum(w*w)-np.sum(D*D)-len(D)*n*h**2)<=1.e-6
    return w
def run(n,h,ring):
    D,N=data(n,ring)
    assert (D>=2*N-1.e-12).all()
    if n>=10 and ring:assert np.sort(D)[2]>=4*sum(i**(-2.5) for i in range(1,(n+1)//2))-1.e-8
    w=levels(D,n,h)
    gaps=w-w[0]
    cost=gaps.cumsum()
    E=np.sort(D)
    CD=E.cumsum()
    CN=np.sort(2*N).cumsum()
    u=2+np.argmin(cost[2:]/CD[2:])
    a=2+np.argmin(cost[2:]/CN[2:])
    if ring and h<=.25 and n>=17:
        assert np.min(cost-.625*CD+.15*np.arange(1,len(D)+1))>=-1.e-7
    return [n,h,"ring" if ring else "open",w[0],gaps[1],gaps[2],E[2],
        u+1,cost[u]/CD[u],a+1,cost[a]/CN[a],int(np.sum(gaps<=2)),int(np.sum(gaps<=4)),
        int(np.sum(gaps<=6)),np.log(np.sum(np.exp(-2*gaps))),np.log(np.sum(np.exp(-4*gaps)))]
COL="n h geometry minimum gap1 gap2 classgap k ratio kw wallratio mult2 mult4 mult6 logZ2 logZ4".split()
def main():
    if len(sys.argv)==1:
        samples=[run(7,h,r) for h,r in itertools.product((.25,1.),(False,True))]
        print("All energy sums",len(samples))
        return
    lo,hi=map(int,sys.argv[2:4])
    tic=time.monotonic()
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(COL)
        for n,h,r in itertools.product(range(lo,hi+1),(.1,.25,.63,1.,1.25),(False,True)):
            a=run(n,h,r)
            w.writerow(a)
            out.flush()
            print("done",n,h,r,a[8],"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
