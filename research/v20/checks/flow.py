"""Spin-resolved current for the conditional Gibbs moment.
Spin convention is U=exp(+itH). Programs use ordinary traces.
"""
from pathlib import Path
import importlib.util
spec=importlib.util.spec_from_file_location("spectrum",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh
from scipy.integrate import simpson
import argparse,csv,time

def labels(n):
    return 1.-2.*((np.arange(2**n)[:,None]>>np.arange(n-1,-1,-1))%2)
def setup(n,L,h,beta,q,b):
    R=n-L
    Z=labels(R)
    A=labels(L-b)
    S=labels(b)
    H=sp.ising(R,h)
    bond=(np.arange(L,n)[None,:]-np.arange(L)[:,None])**(-2.5)
    direct=A@bond[:L-b]@Z.T
    force=S@bond[L-b:]@Z.T
    Bs=[]
    for z in range(2**b):
        w,V=eigh(H+np.diag(force[z]),driver="evd",check_finite=False)
        w=np.exp(-beta*(w-w[0]))
        w/=w.sum()
        Bs.append((V*(w**(-q)))@V.T)
    return np.array(Bs),direct

def currents(x,pars,L,h,q,b):
    Bs,direct=pars
    A,S=2**(L-b),2**b
    R=Bs.shape[-1]
    p=1./(1.-2*q)
    # Use the moment (sum tr Y_z^p)^(1/p).
    X=x.reshape(A,S,R,R)
    XR=X.transpose(1,2,0,3).reshape(S,R,A*R)
    H=XR@XR.conj().transpose(0,2,1)
    Y=Bs@H@Bs
    w,V=np.linalg.eigh(Y)
    w=np.maximum(w,0.)
    mass=(w**p).sum()
    W=Bs@((V*(w**(p-1))[:,None,:])@V.conj().transpose(0,2,1))@Bs
    W/=mass
    D=(W@XR).reshape(S,R,A,R).transpose(2,0,1,3)
    # 2 Re tr (WX)^* i H X. H is the generator on rows.
    deep=-2*np.imag((D.conj()*direct[:,None,:,None]*X).sum())
    z=np.arange(S)
    torque=np.array([-2*h*np.imag(np.vdot(D,X[:,z^(1<<j)])) for j in range(b)])
    return np.log(mass)/p,deep,torque
def evalcase(n,h,beta,q,gap,t,bset,steps,pulse=False):
    L=n-gap-4
    eig=sp.blocks(n,h)
    idx=np.arange(0,2**n,16)
    W,_,_=sp.parts(n-L,h,beta)
    B=sp.rows(eig,t,idx)
    G=sp.effect(B,L,W)
    w,V=eigh(G,check_finite=False)
    v=V[:,-1]
    x=np.kron(v[:,None],W)
    params={b:setup(n,L,h,beta,q,b) for b in bset}
    y0=x[:len(x)//2]
    y1=x[len(x)//2:][::-1]
    data=[(en,Q,Q.T@(y0+s*y1)) for s,(en,Q) in zip([1,-1],eig)]
    J={b:[] for b in bset}
    ts=np.linspace(0,t,steps+1)
    for u in ts:
        Z=[Q@(np.exp(1j*u*en)[:,None]*col) for en,Q,col in data]
        Y=np.concatenate([Z[0]+Z[1],(Z[0]-Z[1])[::-1]],axis=0)*.5
        for b in bset:
            val,deep,tor=currents(Y,params[b],L,h,q,b)
            J[b].append([val,deep,*tor])
    assert abs(np.linalg.norm(Y[idx])**2+np.linalg.norm(Y[-1-idx])**2-w[-1])<1.e-9
    def quad(x):
        return simpson(x,x=ts,axis=0)
    for b in bset:
        F=np.array(J[b])
        total=F[-1,0]-F[0,0]
        QI=quad(F[:,1:])
        ds=QI[0]
        absolute=quad(abs(F[:,2:]).sum(axis=1))
        signed=QI[1:].sum()
        error=abs(total-signed-ds)
        coarse=abs(total-simpson(F[::2,1:].sum(axis=1),x=ts[::2]))
        # Use the maximum derivative envelope observed to flag quadrature issues.
        yield [n,h,beta,gap,t,q,b,steps,w[-1],total,signed,absolute,ds,error,coarse,*QI[1:]]
COLUMNS="n,h,beta,gap,time,q,b,steps,maxG,delta,transverse,abs_sum,deep,error,coarse".split(",")
def main():
    P=argparse.ArgumentParser()
    P.add_argument("--output",type=Path)
    P.add_argument("--full",action="store_true")
    P.add_argument("--steps",type=int,default=160)
    a=P.parse_args()
    jobs=[(8,.63,.71,1,3.)]
    if a.full:
        jobs=[(n,h,beta,gap,tt) for beta in (.71,2.) for h in (.63,.25,1.) for n,gap in ((8,1),(9,1),(10,1),(10,2)) for tt in (2.,8.,16.)]
    t0=time.monotonic()
    if a.output:
        a.output.parent.mkdir(exist_ok=True,parents=True)
        f=a.output.open("x",encoding="utf-8",newline="")
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(COLUMNS+["site%d"%(i+1) for i in range(5)])
    for i,(n,h,beta,gap,t) in enumerate(jobs):
        L=n-gap-4
        # Odd number of samples for Simpson integration.
        steps=max(64,int(a.steps*t/4)*4)
        rows=list(evalcase(n,h,beta,.08,gap,t,range(1,L+1),steps))
        err=max(r[13] for r in rows)
        print("job",i+1,n,h,beta,gap,t,"err %.4g"%err,"elapsed %.1f"%(time.monotonic()-t0),flush=True)
        if a.output:
            for r in rows:writer.writerow(r+[""]*(5-L+L-r[6]))
            f.flush()
        else:
            for r in rows:print("b=%d p=%.8f delta=%+.7f X=%+.7f abs=%.8f deep=%+.7f"%tuple(r[k] for k in (6,8,9,10,11,12)))
            assert err<2.e-6
    if a.output:f.close()
if __name__=="__main__":
    main()
