"""Rayleigh selection, compression and time propagation in finite dimension."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, argparse, store

def frames(rng,n):
    vals=np.linspace(-1,1,n)
    vals[n//2-1:n//2+2]=0
    U=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
    D=np.array([np.outer(c,c.conj()) for c in U.T])
    A=np.tensordot(np.arange(n),D,1)
    J=1j*(vals[None,:]-vals[:,None])*A
    return vals,U,J

def selection():
    yield "n inner outer velocity top gap residual_square gradient_error variational_error overlap".split()
    rng=np.random.default_rng(39840)
    for n in (21,31,41,51):
        for k in range(24):
            h,U,J=frames(rng,n)
            e=rng.uniform(.2,.48)
            wide=rng.uniform(.55,.98)
            small=abs(h)<=e
            mask=abs(h)<=wide
            w,f=np.linalg.eigh(J[np.ix_(small,small)])
            x=np.zeros(n,complex)
            x[small]=f[:,-1]
            v=w[-1]
            top=np.linalg.eigvalsh(J[np.ix_(mask,mask)])[-1]
            raw=J@x-v*x
            cut=np.clip((wide-abs(h))/(wide-e),0.,1.)
            g=raw*cut
            step=1/(4*max(norm(J,2),1.))
            y=x+step*g
            gain=np.vdot(y,J@y).real-v*norm(y)**2
            lhs=2*step*np.vdot(g,raw).real+step**2*(np.vdot(g,J@g).real-v*norm(g)**2)
            ge=abs(gain-lhs)
            ve=max(0.,step*norm(g)**2-gain,gain-(top-v)*norm(y)**2)
            cross=abs(np.vdot(g,x))
            assert max(ge,ve,cross)<1e-10
            yield n,e,wide,v,top,top-v,norm(g)**2,ge,ve,cross

def propagation():
    yield "n t q v quadrature parts drift".split()
    rng=np.random.default_rng(90840)
    ns,ws=np.polynomial.legendre.leggauss(48)
    for n in (10,17,24,31):
        for j in range(24):
            h,U,J=frames(rng,n)
            t=rng.uniform(.3,6.)
            q=rng.uniform(-.3,.3)
            v=rng.uniform(-1.,1.)
            y=rng.normal(size=n)+1j*rng.normal(size=n)
            y/=norm(y)
            S=(U*np.exp(1j*q*np.arange(n)))@dag(U)
            comm=(h[:,None]-h[None,:])*S
            whole=np.exp(1j*t*h)*(S@y)-np.exp(-1j*q*v*t)*S@(np.exp(1j*t*h)*y)
            offset=.085
            b=(J@y-v*y)*(abs(h)>offset)
            inv=np.divide(b,h,out=np.zeros_like(b),where=abs(h)>offset)
            total=0j
            integral=0j
            correction=0j
            def w(s):
                return np.exp(-1j*q*v*s)*np.exp(1j*(t-s)*h)
            for u,a in zip(ns,ws):
                s=(1+u)*t/2
                total+=1j*a*t/2*w(s)*((comm+q*v*S)@(np.exp(1j*s*h)*y))
                integral+=a*t/2*w(s)*(S@b)
                correction+=a*t/2*w(s)*((comm+q*v*S)@inv)
            endpoint=1j*(w(t)-w(0))*(S@inv)
            err=norm(total-whole)
            parts=norm(integral-endpoint+correction)
            assert max(err,parts)<1e-10
            yield n,t,q,v,err,parts,norm(whole)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    store("selection",selection(),a.save)
    store("duhamel",propagation(),a.save)
