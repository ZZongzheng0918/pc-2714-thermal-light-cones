"""Exact isolated-energy windows followed by actual coupled evolution."""
from pathlib import Path
import sys,importlib.util, csv,time,argparse
spec=importlib.util.spec_from_file_location("sp",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh,expm

def basis(n,h):
    pairs=sp.blocks(n,h)
    return [(f,w,np.vstack([V,f*V[::-1]])/np.sqrt(2.)) for f,(w,V) in zip((1,-1),pairs)]
def bands(G,spec,width):
    mx=-1.
    for f,w,V in spec:
        A=V.T@G@V
        keys=np.floor(w/width)
        for j in np.unique(keys):
            ix=np.flatnonzero(keys==j)
            ev,S=eigh(A[np.ix_(ix,ix)])
            if ev[-1]>mx:
                mx=ev[-1]
                best=(mx,V[:,ix]@S[:,-1],f,j,len(ix))
    return best
def norm2(x):return float(np.vdot(x,x).real)
def sectors(n,h):
    F=sp.blocks(n,h)
    def rotate(Y,t):
        a,b=np.split(Y,2)
        C=[V@(np.exp(1j*t*w)[:,None]*(V.T@(a+f*b[::-1]))) for f,(w,V) in zip((1,-1),F)]
        return np.vstack((C[0]+C[1],(C[0]-C[1])[::-1]))*.5
    return F,rotate

def calc(n,h,beta,gap,delta,prot,ts,tref=12.):
    l=n-gap-4
    b=1<<(n-l)
    a=1<<l
    eig,rot=sectors(n,h)
    idx=np.arange(0,1<<n,16)
    W,Vr,pr=sp.parts(n-l,h,beta)
    wl,L=eigh(sp.ising(l,h))
    wr=np.diag(Vr.T@sp.ising(n-l,h)@Vr)
    B=sp.rows(eig,tref,idx)
    G=sp.effect(B,l,W)
    mx,v,f,j,rank=bands(G,basis(l,h),delta)
    wf=(j+.5)*delta
    Y=np.kron(v[:,None],W)
    ref=wf+wr
    x=np.arange(1<<n)
    z=1.-2.*((x[:,None]>>np.arange(n-1,-1,-1))%2)
    mag=z[:,-4:].sum(axis=1)
    mask=abs(mag)==4
    Hcross=np.sum(np.array([z[:,i]*z[:,r]*(r-i)**(-2.5) for i in range(l) for r in range(l,n)]),axis=0)
    # In the eigenbases of both decoupled pieces, the third index is the
    # inert register that purifies the thermal suffix.
    dL=wl[:,None,None]-wf
    dR=wr[None,:,None]-wr[None,None,:]
    d=dL+dR
    def trans(X):
        return np.einsum("kl,lrj,rs->ksj",L.T,X.reshape(a,b,b),Vr,optimize=True)
    def stats(X):
        C=trans(X)
        prob=abs(C)**2
        full=norm2(d*C+trans(Hcross[:,None]*X))
        wt=np.sum(abs(X)**2,axis=1)
        m2=np.sum(wt*mag**2)
        p=np.sum(wt[mask])
        assert abs(np.sum(wt)-1.)<2.e-9
        assert 16*p<=m2+1.e-9
        return [p,m2,m2-4.,np.sqrt(full),np.sqrt(np.sum(prob*d*d)),
                np.sqrt(np.sum(prob*dL*dL)),np.sqrt(np.sum(prob*dR*dR)),
                np.sum(prob*dL*dR),np.sum(prob[abs(d)>4.]),np.sum(prob*np.exp(.1*abs(d)))]
    base=stats(Y)
    if prot=="reverse":
        mid=rot(Y,2.)
        mid*=z[:,l,None]
        bmid=stats(mid)
    for t in ts:
        if prot=="free": X=rot(Y,t); prev=base
        else: X=rot(mid,-t);prev=bmid
        out=stats(X)
        assert abs(out[3]-prev[3])<1.e-8
        if t==tref and prot=="free":assert abs(out[0]-mx)<1.e-8
        assert abs(out[4]**2-out[5]**2-out[6]**2-2*out[7])<1.e-7
        yield [n,l,h,beta,gap,delta,prot,t,f,int(j),rank,mx,base[0],*out]
COL="n,l,h,beta,gap,width,protocol,t,parity,window,rank,peak,start,prob,M2,offdiag,sigmaH,sigmaF,sigmaL,sigmaR,cross,tail4,exp_moment".split(",")
def schedule():
    for n in (8,9,10,11,12):
        for h in (.63,.25,1.):
            for beta in (.71,2.,4.):
                for width in (.01,.3):
                    for p in ("free","reverse"):
                        yield (n,h,beta,2,width,p)
def main():
    P=argparse.ArgumentParser()
    P.add_argument("--output",type=Path)
    P.add_argument("--jobs",type=int)
    a=P.parse_args()
    if not a.output:
        for p in ("free","reverse"):
            rows=list(calc(8,.63,.71,2,.01,p,[0,.5,2,12]))
            print(p,"checks",len(rows),"max joint rms",max(z[17] for z in rows))
        return
    t0=time.monotonic()
    with a.output.open("x",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(COL)
        ts=[0.,.125,.25,.5,1.,2.,3.,4.,6.,8.,10.,12.,16.,20.,24.,32.]
        for j,args in enumerate(schedule(),1):
            if a.jobs and j>a.jobs:break
            w.writerows(calc(*args,ts))
            f.flush()
            print(j,args,"elapsed %.2fs"%(time.monotonic()-t0),flush=True)
if __name__=="__main__":main()
