"""PC-2714. Finite gap tests with static Gibbs contrasts and real sources."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, chain, projection, store, norm, dag, gibbs, argparse

def data(k):
    n=3+(k%2)
    h=.12+.021*((13*k+1)%100)
    beta=.13+.011*((27*k+3)%100)
    ops,J,fields=chain(n,2.5,h)
    H=sum(fields)+sum(J.values())
    E,U=np.linalg.eigh(H.real)
    W=(E[:,None]-E).ravel()
    src=(U.T@(1j*ops[0][1])@gibbs(H,beta)@U).real.ravel()
    assert abs(norm(src)-1)<1.e-10
    P=[projection(n,J,fields,list(range(i)),beta,steps=25)[0].real for i in (1,2)]
    D=P[1]@P[1].T-P[0]@P[0].T
    C=np.diag(J[0,n-1]).real
    C=(C[:,None]-C[None,:]).ravel()
    rot=np.kron(U,U)
    L=D@rot
    M=D@(C[:,None]*rot)
    return n,h,beta,W,src,L,M

def low(t):
    a=np.clip(np.abs(t)-1.,0.,1.)
    b=np.exp(-1/np.maximum(1.e-8,a))
    c=np.exp(-1/np.maximum(1.e-8,1-a))
    return c/(c+b)

def sinc4hat(t):
    # Fourier transform of normalized sinc(t)^4.
    u=np.minimum(np.abs(t),4.)
    return (np.maximum(0,4-u)**3-4*np.maximum(0,2-u)**3)/32

def scan():
    yield "case n h beta step S nu g D derivative sector identity bilateral pass low high G_pos minus outside".split()
    for k in range(100):
        n,h,beta,W,src,L,M=data(k)
        S=.9+(k%15)*.24
        gaps=S*(W[:,None]-W)
        # q(s)=sum -sin((b-a)s) K_ab X_a X_b .
        K=L.T@M
        D0=K*gaps
        d0=.13+.001*k
        T=2.+(k%10)*.6
        hi=sinc4hat(d0*gaps)
        lo=low(T*gaps)
        band=hi*(1-lo)
        outside=np.max(abs(band[(abs(gaps)<1/T)|(abs(gaps)>4/d0)]))
        assert outside==0
        mat=[D0,D0*band,D0*hi*lo,D0*(1-hi)]
        S0=S*W[np.argmax(abs(src))]
        dt=1.e-5/(1+abs(gaps).max())
        for step in range(1,101):
            nu=S0+(step-50.5)*.14
            A=S*W-nu
            X=src/(1+A*A)
            Y=X*A
            Z=X+1j*Y
            LX=L@X
            LY=L@Y
            g=LY@(M@X)-LX@(M@Y)
            D=LX@LX+LY@LY
            vals=[X@(a@X) for a in mat]
            err=abs(g-vals[0])
            sec=abs(g-sum(vals[1:]))
            vec=np.exp(1j*dt*A)*X
            fd=-np.imag(np.vdot(L@vec,M@vec))/dt
            errd=abs(g-fd)
            # Independent variation-of-constants check for both signs.
            t=(step/100.)*d0
            resid=0.
            for s in (t,-t):
                p=np.exp(1j*s*A)
                past=np.expm1((-1+1j*A)*s)/(-1+1j*A)*src
                future=np.expm1((1+1j*A)*s)/(1+1j*A)*src
                U=np.cosh(s)*X+1j*np.sinh(s)*Y-.5*(np.exp(s)*past-np.exp(-s)*future)
                V=np.cosh(s)*Y-1j*np.sinh(s)*X+.5j*(np.exp(s)*past+np.exp(-s)*future)
                resid=max(resid,norm(p*X-U),norm(p*Y-V))
            assert max(errd,err,sec,resid)<1.e-9
            yield (k,n,h,beta,step,S,nu,g,D,errd,sec,err,resid,vals[1],vals[2],vals[3],
                   max(vals[1],0)**2/(D+1.e-12),int(vals[1]*g < -1.e-14),outside)

def directions():
    yield "case n h beta step eps primal upper gap residual signed cost scaled_cost ridge scaled_ridge".split()
    for k in range(100):
        n,h,beta,W,src,L,M=data(k)
        S=1.1+(k%17)*.22
        A=S*(W-W[np.argmax(abs(src))])+.11*(k%9-4)
        Z=src/(1-1j*A)
        l=L@Z
        m=M@Z
        # Optimize a real diagonal multiplier on the receiving coordinates,
        # with ridge measured before rescaling. Quadratic dual test.
        b=-np.imag(l.conj()*m)
        diag=abs(l)**2
        lam=diag.max()*.0003
        q=diag+lam
        x=np.zeros_like(b)
        y=x.copy()
        lip=q.max()
        best=0.
        u=float(b@(b/q))
        ub=1.e10
        for step in range(1,101):
            xx=y+(b-q*y)/lip
            y=xx+(step-1)/(step+2)*(xx-x)
            x=xx
            res=norm(b-q*x)
            val=x@(2*b-q*x)
            best=max(best,val)
            ub=min(ub,val+res**2/q.min())
            assert best<=u+1.e-12 and u<=ub+1.e-12
            c=x/max(norm(x),1.e-30)
            g=c@b
            d=(c*c)@diag
            eps=10**(-step*.08)
            cost=max(g,0)**2/d if d>0 else 0
            scaled=max(eps*g,0)**2/(d*eps**2) if d>0 else 0
            ridge=max(g,0)**2/(d+lam)
            reg=max(eps*g,0)**2/(d*eps**2+lam)
            assert abs(cost-scaled)<1.e-12 and reg<=ridge+1.e-12 and cost<=norm(m)**2+1.e-12
            yield k,n,h,beta,step,eps,best,ub,ub-best,res,g,cost,scaled,ridge,reg

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    save=p.parse_args().record
    store("scan",scan(),save)
    store("directions",directions(),save)
