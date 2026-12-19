"""Construct optimal strict lowering maps on finite energy flags.
Thresholds in these finite tests are kept away from singular pivots.
"""
from pathlib import Path
import csv,sys,importlib.util,itertools,time
def load_file(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m
q=load_file("quench")
sp=q.sp
import numpy as np
from scipy.linalg import eigh,eigvalsh,svdvals,qr

def detector(B,energy,eps):
    # B has orthonormal rows in the incoming energy basis.
    # A Schur complement in the row space gives the positive pivots
    # of B* B - eps^2 I in energy order.
    r,n=B.shape
    assert len(energy)==n and np.min(np.diff(energy))>=-1.e-10
    assert np.linalg.norm(B@B.conj().T-np.eye(r))<1.e-7
    G=eps**2*np.eye(r,dtype=B.dtype)
    raw=[]
    piv=[]
    for i in range(n):
        b=B[:,i]
        a=np.linalg.solve(G,b)
        z=np.vdot(b,a).real-1.
        if z>0.:
            row=np.zeros(n,dtype=B.dtype)
            row[i:]=a.conj()@B[:,i:]
            row[i]-=1.
            raw.append(row)
            piv.append(i)
        G-=np.outer(b,b.conj())
    assert len(raw)==r,(n,r,piv)
    # Later rows have stricter support. Preserve each structural zero.
    A=np.zeros_like(B)
    for j in range(r-1,-1,-1):
        row=raw[j]
        for _ in range(2):
            row-=(row@A[j+1:].conj().T)@A[j+1:]
        row[:piv[j]]=0
        A[j]=row/np.linalg.norm(row)
    assert np.linalg.norm(A@A.conj().T-np.eye(r))<1.e-7
    loss=svdvals(B-(B@A.conj().T)@A)[0]
    assert loss<=eps+1.e-6,(loss,eps)
    shift=float(np.min(energy[piv]-energy[:r]))
    for i,k in enumerate(piv):
        assert not np.any(A[i,:k])
    # Dual certificate. Any larger displacement has to discard this direction.
    j=int(np.argmin(energy[piv]-energy[:r]))
    critical=piv[j]
    lower=svdvals(B[:,:critical+1])[j]
    assert lower>eps-1.e-7,(lower,eps)
    return A,shift,piv,loss,lower

def make(d,h,eps,defects=0):
    e,V=eigh(sp.ising(d,h),driver="evd")
    M=np.array([d-2*i.bit_count() for i in range(1<<d)])
    B=V[abs(M)>=d-2*defects]
    A,g,piv,loss,dual=detector(B,e,eps)
    return e,V,B,A,g,piv,loss,dual
def random_tests():
    # Random complex projection ranges and degenerate levels.
    rng=np.random.default_rng(111702)
    count=0
    for n,r in itertools.product([8,12,23,41], [1,2,5]):
        for _ in range(8):
            e=np.sort(rng.integers(0,11,n)).astype(float)
            B=qr(rng.normal(size=(n,r))+1j*rng.normal(size=(n,r)),mode="economic")[0].conj().T
            eps=rng.uniform(.07,.95)
            A,g,piv,loss,dual=detector(B,e,eps)
            w=e[:r,None]-e[None,:]
            assert np.max(abs(A[w > -g+1.e-10]),initial=0.)<1.e-10
            for i in range(n):
                # Check all flags independently of the triangular construction.
                assert sum(svdvals(B[:,:i+1])>eps)==sum(j<=i for j in piv)
            for beta in (.1,.9,4.):
                ref=np.exp(-beta*e)
                prob=np.sum(ref*np.sum(abs(A)**2,axis=0))/ref.sum()
                assert prob<=np.exp(-beta*g)+1.e-9
            count+=1
    print("Complex projections with repeated energies",count)
def scans(d,h,defects,epslist):
    e,V=eigh(sp.ising(d,h),driver="evd")
    M=np.array([d-2*i.bit_count() for i in range(1<<d)])
    for k in defects:
        B=V[abs(M)>=d-2*k]
        for eps in epslist:
            A,g,piv,loss,dual=detector(B,e,eps)
            for beta in (.71,2.,4.):
                ref=np.exp(-beta*(e-e[0]))
                ref/=ref.sum()
                q1=np.sum(ref*np.sum(abs(A)**2,axis=0))
                q2=np.sum(ref*np.sum(abs(B)**2,axis=0))
                assert q1<=np.exp(-beta*g)+1.e-9
                assert np.sqrt(q2)<=np.sqrt(q1)+loss+1.e-7
                yield [d,h,k,eps,beta,len(A),g,piv[0],piv[-1],loss,dual,q1,q2,np.exp(-beta*g)]
COL="d h defects eps beta rank drop pivot_first pivot_last loss next_loss price event ceiling".split()
def main():
    random_tests()
    if len(sys.argv)==1:
        assert len(list(scans(5,.63,(0,1),(.11,.41))))==12
    else:
        tic=time.monotonic()
        with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
            w=csv.writer(out,lineterminator="\n")
            w.writerow(COL)
            for d,h in itertools.product(range(4,13),(.25,.63,1.)):
                w.writerows(scans(d,h,(0,1),(.051,.113,.251,.413,.615)))
                out.flush()
                print(d,h,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
