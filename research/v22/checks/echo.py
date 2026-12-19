"""Return through the actual coupled unitary with a norm-one lowering test.
Use incoming pure vectors optimized in a single width-.01 parity block.
"""
import importlib.util,time,sys,csv,itertools
from pathlib import Path
s=importlib.util.spec_from_file_location("flag",Path(__file__).with_name("flag.py"))
g=importlib.util.module_from_spec(s)
s.loader.exec_module(g)
q=g.q
sp=q.sp
import numpy as np
from scipy.linalg import eigh
def norm2(X):return float(np.vdot(X,X).real)
def readout(Y,V,A):
    n=len(V)
    Z=Y.reshape(-1,n,Y.shape[1]).transpose(1,0,2).reshape(n,-1)
    r=len(A)
    W=(A@V.T)@Z
    test=norm2(W)
    out=V[:,:r]@W
    out=out.reshape(n,-1,Y.shape[1]).transpose(1,0,2).reshape(Y.shape)
    assert abs(norm2(out)-test)<1.e-9
    return out,test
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
        mx,v,parity,j,rk=q.bands(sp.effect(rows,l,W),q.basis(l,h),.01)
        X=np.kron(v[:,None],W)
        target=.01*(j+.5)
        DE=eL[:,None,None]-target
        DR=eR[None,:,None]-eR[None,None,:]
        DF=DE+DR
        def isolated(X):
            return np.einsum("il,lrk,rj->ijk",VL.T,X.reshape(L,128,128),VR,optimize=True)
        base=isolated(X)
        assert np.linalg.norm(base[abs(DF)>.00500001])<1.e-8
        for t in times:
            Y=rotate(X,t)
            event=norm2(Y.reshape(-1,1<<d,128)[:,[0,-1],:])
            if t==12:assert abs(event-mx)<1.e-8
            for eps,(e,V,B,A,shift,piv,loss,dual) in zip(epslist,flags):
                Z,p=readout(Y,V,A)
                assert abs(norm2(Y)-1)<1.e-8
                assert event**.5<=p**.5+loss+1.e-8
                assert p>0
                # Apply the adjoint without obtaining a left-only inverse.
                reverse=rotate(Z,-t)
                P=abs(isolated(reverse))**2/p
                assert abs(P.sum()-1.)<1.e-7
                outside=P[DF>-shift/2].sum()
                inside=P[DF<=-shift/2].sum()
                assert abs(outside+inside-1)<1.e-7
                gain=float(np.sum(-DF*P))
                sender=float(np.sum(-DE*P))
                bath=float(np.sum(-DR*P))
                assert abs(gain-sender-bath)<1.e-7
                back=norm2(v.conj()@reverse.reshape(L,-1))/p
                price=np.sum((abs(A)**2)*np.exp(-beta*(e-e[0]))[None,:])/np.sum(np.exp(-beta*(e-e[0])))
                assert price<=np.exp(-beta*shift)+1.e-8
                if t==0.:
                    assert abs(back-1.)<1.e-7
                    assert abs(sender)<.00501
                yield [n,h,beta,t,eps,int(j),parity,rk,mx,event,p,loss,shift,price,inside,outside,gain,sender,bath,back]
COL="n h beta t eps window parity multiplicity best event detected loss drop price inside outside gain sender bath return".split()
def main():
    if len(sys.argv)==1:
        z=list(run(9,.63,(.71,),(0.,12.),(.051,.251)))
        print("Coherent lowering and inverse dynamics",len(z))
        return
    tic=time.monotonic()
    lo,hi=map(int,sys.argv[2:4])
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(COL)
        for n,h in itertools.product(range(lo,hi+1),(.25,.63,1.)):
            print("start",n,h,flush=True)
            for k,r in enumerate(run(n,h,(.71,2.,4.),(0.,2.,8.,12.,24.),(.051,.113,.251)),1):
                w.writerow(r)
                if k%9==0:
                    out.flush()
                    print(n,h,k,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
