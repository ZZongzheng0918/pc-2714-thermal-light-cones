"""Pinch a Gibbs input at one cut and observe the suffix at several advances."""
from pathlib import Path
import importlib.util,time,sys,csv
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh

def tail(S,m):
    d=len(S)//m
    return np.einsum("axay->xy",S.reshape(d,m,d,m))
def calc(S,Vg,p):
    w=np.linalg.eigvalsh(Vg@S@Vg)
    return np.sum(np.maximum(w,0.)**p)**(1./p)
def job(n,l,h,beta,times):
    q=.08
    p=1./(1.-2*q)
    r=1<<(n-l)
    d=1<<l
    H=sp.ising(n,h)
    w,V=eigh(H,check_finite=False,driver="evd")
    wt=np.exp(-beta*(w-w[0]))
    wt/=wt.sum()
    rho=(V*wt)@V.T
    sign=np.repeat(np.array([(-1)**int(i).bit_count() for i in range(d)]),r)
    pin=(rho+sign[:,None]*rho*sign[None,:])*.5
    inj=np.sum(H*(pin-rho).T)
    assert inj>=-1.e-9
    A=V.T@pin@V
    # Only diagonal prefix blocks enter frozen evolution. Internal X on
    # the prefix has no diagonal block.
    secs=[]
    for i in range(d):
        k=slice(i*r,(i+1)*r)
        x,U=eigh(H[k,k],check_finite=False)
        secs.append((x,U,U.T@pin[k,k]@U))
    def ref(m):
        x,U=eigh(sp.ising(m,h),check_finite=False)
        probs=np.exp(-beta*(x-x[0]))
        probs/=probs.sum()
        return (U*probs**(-q))@U.T
    refrows=[ref(n-l-i) for i in range(min(4,n-l))]
    N0=calc(tail(pin,r),refrows[0],p)
    for t in times:
        U=V*np.exp(1j*t*w)
        full=tail((U@A)@U.conj().T,r)
        fr=np.zeros_like(full)
        for x,Q,C in secs:
            Z=Q*np.exp(1j*t*x)
            fr+=(Z@C)@Z.conj().T
        assert abs(np.trace(full)-1)<2.e-9 and abs(np.trace(fr)-1)<2.e-9
        for adv,B in enumerate(refrows):
            M=len(B)
            P=tail(full,M)
            F=tail(fr,M)
            nf=calc(F,B,p)
            ne=calc(P,B,p)
            plus=calc(P-F,B,p)
            assert ne<=nf+plus+2.e-10
            if t==0: assert plus<1.e-9
            yield [n,l,h,beta,t,adv,inj,N0,nf,ne,plus]
def main():
    if len(sys.argv)==1:
        rows=list(job(7,3,.63,.71,[0.,1.,2.]))
        print("Positive part of the retarded functional checked",len(rows))
        return
    t0=time.monotonic()
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow("n,l,h,beta,time,advance,energy,input,frozen,full,positive".split(","))
        for n,l in ((8,4),(9,4),(10,5),(11,5)):
            for h in (.25,.63,1.):
                for beta in (.71,2.,4.):
                    w.writerows(job(n,l,h,beta,[0,.25,.5,1.,2.,3.,4.,6.,8.,10.,12.,16.]))
                    f.flush()
                    print(n,l,h,beta,"elapsed %.1f"%(time.monotonic()-t0),flush=True)
if __name__=="__main__":
    main()
