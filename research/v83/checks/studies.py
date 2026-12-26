"""Hostile receiver iteration, child averages and a moving reference."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, store, norm, argparse

def search():
    yield "case step edges time width initial total diag close inversions far upper dual residual".split()
    for case in range(100):
        rng=np.random.default_rng(83000+case)
        m=22+case%19
        d=np.arange(m)
        l=d+rng.integers(-4,5,m)
        l[::3]=d[::3]
        rho=np.minimum(2.**(l-d),2.**(1.5*(d-l)))
        x=rng.normal(size=(m,6))+1j*rng.normal(size=(m,6))
        x=x/norm(x,axis=1)[:,None]
        shifts=rng.normal(size=x.shape)
        horizon=(case%8+1)/6
        x*=rho[:,None]*np.maximum(1-abs(shifts*horizon),0)
        A=(x@x.conj().T).real
        w=case%4
        near=(abs(d[:,None]-d)<=w)|(abs(l[:,None]-l)<=w)
        rev=(~near)&((d[:,None]-d)*(l[:,None]-l)<0)
        remote=~(near|rev)
        B=A*remote
        eig=np.linalg.eigvalsh(B)
        bound=eig[-1]
        step=1/max(np.max(abs(eig)),1.e-12)
        u=rng.normal(size=m)
        u/=norm(u)
        initial=old=u@B@u
        for k in range(1,101):
            u+=step*(B@u)
            u/=norm(u)
            C=A*np.outer(u,u)
            f=C[remote].sum()
            err=norm(B@u-f*u)
            assert old<=f+1.e-11 and f<=bound+1.e-10
            assert abs(np.trace(C))<=1.000001
            old=f
            yield [case,k,m,horizon,w,initial,C.sum(),np.trace(C),C[near].sum(),C[rev].sum(),f,bound,u@B@u,err]

def slabs():
    yield "case step base norm2 child near far ratio excess slack".split()
    m=16
    A=(abs(np.arange(m)[:,None]-np.arange(m))<=1).astype(float)
    for case in range(100):
        rng=np.random.default_rng(83500+case)
        x=rng.normal(size=(m,4))
        g=rng.normal(size=4)
        g/=norm(g)
        delta=1+(case%10)*.03
        for k in range(1,101):
            x=x+.2*(A@x)
            x-=x.mean(axis=0)
            x*=np.sqrt(m*delta)/norm(x)
            x+=g
            C=x@x.T/m**2
            f=C.sum()
            child=np.trace(C)*m
            close=(C*A).sum()
            far=f-close
            slack=(3/m)*child-(abs(C)*A).sum()
            assert abs(f-1)<1.e-10 and slack>=-1.e-10
            if child<2+1.e-10: assert far>=5./8-1.e-10
            yield [case,k,delta,f,child,close,far,child/f,far-f+3*child/m,slack]

def entropy():
    yield "case step eps time a b derivative ratio_derivative normalized limit_err".split()
    for c in range(100):
        for j in range(1,101):
            e=10.**(-2.-.10*j)
            scale=.2+c*.016
            t=scale*np.sqrt(e)
            na=np.sin(t)**2
            a=1-na
            b=2*e+(1-4*e)*na
            d=-np.sin(2*t)*np.log(a*(1-b)/(b*na))+(1-4*e)*np.sin(2*t)*(b-a)/(b*(1-b))
            err=abs(np.sqrt(e)*d+2*scale/(2+scale*scale))
            if j==100: assert err<1.e-8
            yield [c,j,e,t,a,b,d,abs(d)/np.log(1/e),d*np.sqrt(e),err]

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true')
    save=p.parse_args().record
    for name,fun in [('search',search),('slabs',slabs),('entropy',entropy)]:
        store(name,fun(),save)
