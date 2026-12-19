"""Receiver energy pinching, sender return inequality and exterior affinity."""
import importlib.util,sys,csv,time
from pathlib import Path
spc=importlib.util.spec_from_file_location("sp",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spc)
spc.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh,svdvals

def power(v,w):
    return (v*w)@v.conj().T
def pos(A):
    e,Q=eigh((A+A.conj().T)*.5)
    return Q[:,e>0.]@Q[:,e>0.].conj().T
def nrm(x):
    return np.vdot(x,x).real
def root(A):
    w,Q=eigh((A+A.conj().T)/2)
    return power(Q,np.sqrt(np.maximum(w,0.)))
def run(n,h,beta,index,ts):
    L=n-5
    a,b=1<<L,32
    l,VL=eigh(sp.ising(L,h))
    r,VR=eigh(sp.ising(5,h))
    e=l[index]
    W=sp.parts(5,h,beta)[0]
    P=np.zeros(32)
    P[[0,15,16,31]]=1
    base=(P*(W*W).sum(axis=1)).sum()
    z=np.kron(VL,VR)
    D=(l[:,None]+r[None,:]).ravel()
    theta=.08
    q=theta/beta
    assert 0<q<.5
    scaled=np.exp(theta*(D[:,None]-D[None,:]))
    val,V=eigh(sp.ising(n,h),driver="evd")
    Ve=z.T@V
    sy=power(VL,np.exp(theta*(l-e)))
    om=sp.parts(1,h,beta)[0]
    gamma=np.kron(power(VL,np.exp(beta*(e-l))),om@om.T)
    root_gamma=np.kron(power(VL,np.exp(.5*beta*(e-l))),root(om@om.T))
    ri,Qi=eigh(sp.ising(4,h))
    bins=np.floor(ri/.05)
    E=np.diag(np.r_[1.,np.zeros(14),1.])
    Ep=Qi@((Qi.T@E@Qi)*(bins[None,:]==bins[:,None]))@Qi.T
    mark=pos(Ep-.05*np.eye(16))
    assert np.linalg.norm(sp.ising(4,h)@mark-mark@sp.ising(4,h),ord=2)<=.05+1.e-9
    v0=np.kron(VL[:,index,None],W)
    for t in ts:
        phases=np.exp(1j*t*val)
        U=power(Ve,phases)
        tilt=svdvals(scaled*U)[0]
        X=V@(phases[:,None]*(V.T@v0))
        Y=X.reshape(a,32,32)
        Z=Y[:,P>0,:].reshape(a,-1)
        sigma=Z@Z.conj().T
        p=nrm(Z)
        test_max=np.linalg.eigvalsh(sy@sigma@sy)[-1]
        upper=tilt**2*base**(2*q)
        assert test_max<=upper+1.e-9
        B=X.reshape(2*a,-1)
        rho=B@B.conj().T
        C=X.reshape(2*a,16,32).transpose(1,0,2).reshape(16,-1)
        receiver=C@C.conj().T
        pin=np.trace(receiver@Ep).real
        result=np.trace(receiver@mark).real
        assert p<=len(set(bins))*pin+1.e-9
        assert pin<=result+.05+1.e-9
        A=np.trace(root_gamma@root(rho)).real
        scale=max(1.,np.exp(.5*beta*(e-l.min())))
        eta=.01/(scale*scale)
        S=pos(rho-eta*gamma)
        risk=(np.trace((np.eye(len(S))-S)@rho)+eta*np.trace(S@gamma)).real
        assert risk<=np.sqrt(eta)*A+1.e-7
        yield [n,h,beta,index,t,q,p,pin,result,base,test_max,upper,A,eta,risk,np.sqrt(eta)*A]

COL="n,h,beta,index,t,q,prob,pinched,mark,gibbs,weighted_max,upper,affinity,eta,risk,affinity_bound".split(",")
def main():
    if len(sys.argv)==1:
        print("Joint order, pinching and affinity",len(list(run(7,.63,.71,-1,[.0,.5,2.]))))
        return
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(COL)
        t0=time.monotonic()
        for n in (7,8,9):
            for h in (.25,.63,1.):
                for beta in (.71,2.,4.):
                    for k in (0,-1):
                        w.writerows(run(n,h,beta,k,[0.,.5,2.,4.,8.,12.]))
                        f.flush()
                print(n,h,"elapsed %.1f"%(time.monotonic()-t0),flush=True)
if __name__=="__main__":main()
