"""Physical spectra, ELASTIC readout and strict ladder tests in one run.
All calculations use the original positive saturated Ising interactions.
The SVD uses a numerical cutoff and is never treated as an exact rank oracle.
"""
from pathlib import Path
import csv,importlib.util,sys,time,math,itertools
def load_file(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m
q=load_file("quench")
f=load_file("frequency")
sp=q.sp
import numpy as np
from scipy.linalg import eigh,svd
from scipy.special import zeta
HORIZON=(0.,.5,1.,2.,4.,6.,8.,10.,12.,16.,20.,24.,32.)
PARAMS=(.25,.63,1.)
TEMPS=(.71,2.,4.)
MESH=(.1,.4,1.)
POW=(1,2,4,6)
def project(F,t):
    e,Q=eigh((F+F.T)*.5)
    X=Q[:,abs(e)>t]
    return X@X.T
def expectation(A,rho):return float(np.sum(A*rho.T).real)
def filters(d,h,beta):
    e,V=eigh(sp.ising(d,h),driver='evd')
    w=e[:,None]-e[None,:]
    bits=np.arange(1<<d)
    z=1.-2.*((bits[:,None]>>np.arange(d))%2)
    m=z.sum(axis=1)
    M=V.T@(m[:,None]*V)
    E=V.T@((abs(m)==d)[:,None]*V)
    ref=np.exp(-beta*(e-e.min()))
    ref/=ref.sum()
    K=2*zeta(2.5,1.)
    S=np.zeros_like(M)
    for i in range(d):
        B=z@np.array([abs(i-j)**(-2.5) if i!=j else 0 for j in range(d)])
        S[bits,bits]+=B
        S[bits,bits^(1<<i)]-=B
    S=V.T@S@V
    out=[]
    for eta in MESH:
        chi=f.cut(2*abs(w/eta)-3)
        A=(1-chi)*f.cut(w/eta)*M
        assert np.max(abs(A[w>=-eta]))<1.e-12
        N=chi*M
        Z=chi*S/(K-h)
        soft=project(N,.5*d)
        force=project(Z,.5*d)
        for p in POW:
            X=np.linalg.matrix_power(A,p)
            assert np.linalg.norm(X[w>-p*eta+1.e-10])<1.e-8
            U,x,Vh=svd(X,full_matrices=False,lapack_driver="gesvd")
            tol=1.e-8*max(1.,x[0])
            r=int(sum(x>tol))
            P=Vh[:r].T@Vh[:r]
            Q=U[:,:r]@U[:,:r].T
            # An exact energy flag controls the rank seen below every energy.
            diag=np.diag(P)
            price=float(diag@ref)
            bound=math.exp(-beta*p*eta)
            counts=np.searchsorted(e,e-p*eta+1.e-10,side='right')
            assert np.max(np.cumsum(diag)-counts)<2.e-6
            assert price<=bound+2.e-6
            down=np.diag(X.T@X)@ref
            up=np.diag(X@X.T)@ref
            assert down<=bound*up+1.e-9
            arr=np.array([E,M@M,N@N,Z@Z,soft,force,P,Q,X.T@X,X@X.T])
            base=arr[:,np.arange(len(e)),np.arange(len(e))]@ref
            out.append((eta,p,r,bound,arr,base))
    return V,out
def amplitudes(n,h,beta,ev,B,ts):
    l=n-7
    W=sp.parts(7,h,beta)[0]
    peak,v,parity,window,rk=q.bands(sp.effect(B,l,W),q.basis(l,h),.01)
    X=np.kron(v[:,None],W)
    def encode(X):
        a,b=np.split(X,2)
        return [V.T@(a+s*b[::-1]) for s,(_,V) in zip((1,-1),ev)]
    def dec(Z,t):
        a,b=[V@(np.exp(1j*t*e)[:,None]*z) for z,(e,V) in zip(Z,ev)]
        return np.vstack((a+b,(a-b)[::-1]))*.5
    Z=encode(X)
    for mode in ("free","pulse"):
        if mode=="pulse":
            Y=dec(Z,2.)
            Y*=(1.-2.*((np.arange(1<<n)>>6)%2))[:,None]
            Z=encode(Y)
        for t in ts:
            Y=dec(Z,t if mode=="free" else -t)
            assert abs(q.norm2(Y)-1)<1.e-8
            yield mode,t,Y,[peak,parity,int(window),rk]
def run(n,h,betas=TEMPS,ts=HORIZON):
    ev=sp.blocks(n,h)
    B=sp.rows(ev,12.,np.arange(0,1<<n,16))
    for beta in betas:
        sets={d:filters(d,h,beta) for d in (4,6)}
        for mode,t,Y,meta in amplitudes(n,h,beta,ev,B,ts):
            for d,(V,F) in sets.items():
                X=Y.reshape(1<<(n-d),1<<d,128).transpose(1,0,2).reshape(1<<d,-1)
                rho=V.T@(X@X.conj().T)@V
                assert abs(np.trace(rho)-1)<1.e-8
                for eta,p,r,bound,arr,base in F:
                    values=np.einsum("aij,ji->a",arr,rho).real
                    assert values.min()>-1.e-8 and values[4:8].max()<1+1.e-8
                    if t==12 and d==4 and mode=="free":
                        assert abs(values[0]-meta[0])<1.e-8
                    yield [n,n-7,d,h,beta,mode,t,eta,p,r,bound,*meta,*base,*values]
MEAS="event M2 near2 force2 soft force P Q down up".split()
COL="n l d h beta mode time eta p rank ceiling peak parity window multiplicity".split()+["g_"+x for x in MEAS]+MEAS
def main():
    if len(sys.argv)==1:
        a=list(run(8,.63,(.71,),(0.,2.,12.)))
        assert len(a)==144
        print("Physical ladder diagnostics",len(a))
        return
    tic=time.monotonic()
    lo,hi=map(int,sys.argv[2:4])
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        c=csv.writer(out,lineterminator="\n")
        c.writerow(COL)
        for n,h in itertools.product(range(lo,hi+1),PARAMS):
            for k,row in enumerate(run(n,h),1):
                c.writerow(row)
                if k%624==0:
                    out.flush()
                    print(n,h,k,"elapsed %.1f"%(time.monotonic()-tic),flush=True)
if __name__=="__main__":main()
