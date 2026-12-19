"""Return statistics including the unmeasured sender spectrum.
Controls use a time independent full positive open chain.
"""
import importlib.util,time,sys,csv,itertools,math
from pathlib import Path
spec=importlib.util.spec_from_file_location("echo",Path(__file__).with_name("echo.py"))
z=importlib.util.module_from_spec(spec)
spec.loader.exec_module(z)
g=z.g
q=z.q
sp=z.sp
import numpy as np
from scipy.linalg import eigh,eigvalsh

def entropy(s):
    s=s[s>1.e-15]
    return -float(s@np.log(s))
def run(n,h,betas,times,epslist):
    l=n-7
    L=1<<l
    eL,VL=eigh(sp.ising(l,h))
    d=6
    flags=[g.make(d,h,eps) for eps in epslist]
    ev,rotate=q.sectors(n,h)
    rows=sp.rows(ev,12.,np.arange(0,1<<n,1<<d))
    for beta in betas:
        W,VR,pr=sp.parts(7,h,beta)
        eR=np.diag(VR.T@sp.ising(7,h)@VR)
        G=sp.effect(rows,l,W)
        mx,vopt,parity,j,rk=q.bands(G,q.basis(l,h),.01)
        DR=eR[None,:]-eR[:,None]
        def isolated(X):
            return np.einsum("il,lrk,rj->ijk",VL.T,X.reshape(L,128,128),VR,optimize=True)
        def states():
            yield "optimal",vopt,.01*(j+.5)
            yield "top",VL[:,-1],eL[-1]
        for mode,v,target in states():
            X=np.kron(v[:,None],W)
            DL=target-eL
            gain=DL[:,None,None]+DR
            assert np.linalg.norm(isolated(X)[abs(gain)>.00500001])<1.e-8
            for t in times:
                Y=rotate(X,t)
                event=z.norm2(Y.reshape(-1,1<<d,128)[:,[0,-1],:])
                if t==12 and mode=="optimal":assert abs(event-mx)<1.e-8
                for eps,(e,V,B,A,shift,piv,loss,dual) in zip(epslist,flags):
                    Z,p=z.readout(Y,V,A)
                    assert abs(z.norm2(Y)-1)<1.e-8
                    assert event**.5<=p**.5+loss+1.e-8
                    assert p>0
                    reverse=rotate(Z,-t)
                    T=isolated(reverse)/math.sqrt(p)
                    P=abs(T)**2
                    assert abs(P.sum()-1)<1.e-7
                    inside=P[gain>=shift/2].sum()
                    low=P[(gain>=shift/2)&(DL[:,None,None]>=shift/4)].sum()
                    high=inside-low
                    bath=float(np.sum(P*DR))
                    sender=float(np.sum(P*DL[:,None,None]))
                    def density(X):
                        X=X.reshape(L,-1)
                        return X@X.conj().T
                    s,Q=eigh(density(T))
                    S=entropy(s)
                    assert S>=math.log(p)+beta*bath-1.e-7
                    cut=DR>=shift/4
                    M=density(T[:,cut])
                    m=eigvalsh(M)
                    wt=m.sum()
                    assert wt>=high-1.e-8
                    assert p*m[-1]<=math.exp(-beta*shift/4)+1.e-8
                    # KMS contraction on the full matrix, with no sender dephasing.
                    rev=density(T*np.exp(.5*beta*DR))
                    op=p*eigvalsh(rev)[-1]
                    assert op<=1.+1.e-6,op
                    # Joint concentration of transferred energy and self-information.
                    F=abs(Q.conj().T@T.reshape(L,-1))**2
                    surprise=-np.log(np.maximum(s,1.e-300))
                    gap=np.log(p)+beta*DR.ravel()[None,:]-surprise[:,None]
                    expgap=float(np.sum(F*np.exp(gap)))
                    assert expgap<=op+1.e-7
                    if t==0.:
                        assert abs(sender)<.00501 and abs(S)<1.e-7
                    yield [n,h,beta,t,eps,mode,mx,target,event,p,loss,shift,inside,low,high,wt,m[-1],
                           sender,bath,S,-math.log(s[-1]),1./float(s@s),op,expgap,
                           S-beta*bath-math.log(p),int(np.searchsorted(s[::-1].cumsum(),.9)+1)]
COL="n h beta t eps mode best target event p error delta inside low high bathmass bathmax sender bath entropy minentropy purityrank dual expgap slack rank90".split()
def main():
    if len(sys.argv)==1:
        z1=list(run(9,.63,(.71,),(0.,12.),(.051,.251)))
        print("Joint return",len(z1))
        return
    tic=time.monotonic()
    lo,hi=map(int,sys.argv[2:4])
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(COL)
        for n,h in itertools.product(range(lo,hi+1),(.25,.63,1.)):
            print("start",n,h,flush=True)
            for k,r in enumerate(run(n,h,(.71,2.,4.),(0.,2.,8.,12.,24.),(.051,.251)),1):
                w.writerow(r)
                if k%10==0:
                    out.flush()
                    print(n,h,k,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
