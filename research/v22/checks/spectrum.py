"""Exact diagonalization diagnostics for a thermal suffix.
One BLAS thread. All matrices use ordinary trace. The observed event is
full longitudinal alignment on the last four spins of a finite chain.
The rare toy subspaces are diagnostics, not the universal projector.
"""
import os
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[name]="1"
import sys,time,csv,argparse
import numpy as np
from scipy.linalg import eigh, eigvalsh
from pathlib import Path
from functools import lru_cache

def ising(n,h):
    x=np.arange(2**n)
    z=1.-2.*((x[:,None]>>np.arange(n-1,-1,-1))%2)
    j=np.zeros(len(x))
    for k in range(1,n):
        j+=np.sum(z[:,k:]*z[:,:-k],axis=1)*k**(-2.5)
    A=np.diag(j)
    for k in range(n):
        A[x,x^(1<<k)]=h
    return A

def blocks(n,h):
    M=2**(n-1)
    A=ising(n,h)
    D=A[:M,:M]
    C=A[:M,M:][:,::-1]
    return [eigh(D+s*C,check_finite=False,driver='evd') for s in (1,-1)]

def rows(eig,t,idx):
    m=len(eig[0][0])
    mask=idx>=m
    ix=np.where(mask,2*m-1-idx,idx)
    pair=[]
    for j,(w,V) in enumerate(eig):
        V0=V[ix]
        if j:
            V0[mask]*=-1
        U=(V0*np.exp(1j*t*w))@V.T
        pair.append(U)
    return np.concatenate([(pair[0]+pair[1])*.5,((pair[0]-pair[1])*.5)[:,::-1]],axis=1)

def evolve_rows(eig,t,M):
    half=M.shape[1]//2
    A=M[:,:half]
    B=M[:,half:][:,::-1]
    pair=[(((A+s*B)@V)*np.exp(1j*t*w))@V.T for s,(w,V) in zip((1,-1),eig)]
    return np.concatenate([(pair[0]+pair[1])*.5,((pair[0]-pair[1])*.5)[:,::-1]],axis=1)

@lru_cache(maxsize=24)
def parts(n,h,beta):
    w,V=eigh(ising(n,h),driver="evd",check_finite=False)
    weights=np.exp(-beta*(w-w[0]))
    weights/=weights.sum()
    W=V*np.sqrt(weights)
    return W,V,weights

def effect(B,p,W):
    L=1<<p
    C=B.reshape(len(B)*L,-1)@W
    C=C.reshape(len(B),L,-1).transpose(1,0,2).reshape(L,-1)
    A=C.conj()@C.T
    return A+A[::-1,::-1]

def analyze(A,p,h,beta):
    W,S,pr=parts(p,h,beta)
    L=len(A)
    T=(S.T@A)@S
    avg=(np.diag(T).real*pr).sum()
    w,V=eigh(T,check_finite=False,driver="evd")
    v=V[:,-1]
    # most energetic eighth, the top two eigenstates and their Gibbs weights
    k=max(2,L//8)
    hot=eigvalsh(T[-k:,-k:],check_finite=False)[-1]
    top2=eigvalsh(T[-2:,-2:],check_finite=False)[-1]
    pair=eigvalsh(A[np.ix_([0,-1],[0,-1])],check_finite=False)[-1]
    diff=np.linalg.norm(A-np.diag(np.diag(A)),ord='fro')/np.sqrt(L)
    assert -1.e-8<w[0]<=w[-1]<=1.+1.e-8
    assert hot<=w[-1]+1.e-8 and avg<=w[-1]+1.e-8
    return [avg,w[-1],w[0],hot,pr[-k:].sum(),top2,pr[-2:].sum(),pair,np.dot(abs(v)**2,pr),np.sum(abs(v[-k:])**2),diff]

COLUMNS="n,field,beta,gap,t,protocol,avg,maximum,minimum,hot,hot_gibbs,top2,top2_gibbs,zpair,mode_gibbs,mode_hot,off_diag".split(",")

def run(n,h,beta,times,gaps=(1,2,3),pulse=False):
    eig=blocks(n,h)
    idx=np.arange(0,2**n,16)
    for t in times:
        data=[("free",rows(eig,t,idx))]
        if pulse:
            B=rows(eig,t/2,idx)
            # one pulse on the first spin in the terminal block
            B[:,(np.arange(B.shape[1])&8)!=0]*=-1
            data.append(("pulse",evolve_rows(eig,t/2,B)))
        for kind,B in data:
            for gap in gaps:
                p=n-4-gap
                if p<2: continue
                W,_,_=parts(n-p,h,beta)
                A=effect(B,p,W)
                if t==0:
                    assert np.linalg.norm(A-A[0,0]*np.eye(len(A)))<1.e-9
                yield [n,h,beta,gap,t,kind]+analyze(A,p,h,beta)


def test():
    from scipy.linalg import expm
    n=7
    p=2
    idx=np.arange(0,2**n,16)
    h=.63
    H=ising(n,h)
    ev=blocks(n,h)
    W,_,_=parts(n-p,h,.71)
    E=np.zeros(len(H))
    E[idx]=1
    E[len(H)-1-idx]=1
    P=np.diag(1.-2.*((np.arange(len(H))&8)>0))
    for t in [0,.2,.73,1.4]:
        U=expm(1j*H*t)
        U2=expm(1j*H*t/2)
        for R,V in [(rows(ev,t,idx),U),(evolve_rows(ev,t/2,rows(ev,t/2,idx)@P),U2@P@U2)]:
            assert np.max(abs(R-V[idx]))<2.e-11
            A=effect(R,p,W)
            F=V.conj().T@(E[:,None]*V)
            G=np.einsum('ixjy,yx->ij',F.reshape(4,32,4,32),W@W.T)
            assert np.max(abs(A-G))<2.e-11
    print("Parity blocks, pulse ordering and partial trace checked against full exponentials",flush=True)

def schedule():
    base=[0.,.125,.25,.5,1.,2.,3.,4.,6.,8.,12.,16.]
    for h in [.63,1.,.25]:
        for n in range(8,13):
            yield n,h,.71,base
    for beta in [.71,2.,.15,4.]:
        for h in [.125,.5,.75,.875,.375,.63,1.,.25]:
            if beta==.71 and h in [.63,1.,.25]: continue
            for n in [10,11,12]:
                yield n,h,beta,base
    for depth in [1,2,3,4,5]:
        grid=[(2*k+1)/2**depth for k in range(16*2**(depth-1))]
        for beta in [.71,2.,.15,4.]:
            for h in [.63,1.,.25,.125,.5,.75,.875,.375]:
                for n in [12,11,10]:
                    yield n,h,beta,grid

def main():
    P=argparse.ArgumentParser()
    P.add_argument("--output",type=Path)
    P.add_argument("--seconds",type=int,default=0)
    P.add_argument("--jobs",type=int,default=0)
    a=P.parse_args()
    t0=time.monotonic()
    test()
    if a.output is None: return
    a.output.parent.mkdir(parents=True,exist_ok=True)
    with a.output.open("x",encoding="utf-8",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(COLUMNS)
        count=0
        for i,(n,h,beta,grid) in enumerate(schedule()):
            if a.jobs and i>=a.jobs:break
            for row in run(n,h,beta,grid,pulse=True):
                writer.writerow(row)
                count+=1
                if count%6==0:f.flush()
            f.flush()
            elapsed=time.monotonic()-t0
            print("job %d n=%d h=%.4g beta=%.4g rows=%d elapsed=%.2fs"%(i+1,n,h,beta,count,elapsed),flush=True)
            if a.seconds and elapsed>=a.seconds:break
    print("Complete jobs",i+1 if not a.jobs else min(i+1,a.jobs),"total records",count,flush=True)
if __name__=="__main__":
    main()
