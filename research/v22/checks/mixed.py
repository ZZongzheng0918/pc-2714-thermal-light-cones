"""Independent finite checks for the word factorization, block trial and swap."""
import importlib.util,itertools
from pathlib import Path
spec=importlib.util.spec_from_file_location("filters",Path(__file__).with_name("frequency.py"))
f=importlib.util.module_from_spec(spec)
spec.loader.exec_module(f)
import numpy as np
from scipy.linalg import eigh,svdvals
def safe_schatten(X,r):
    s=svdvals(X)
    if s[0]==0:return 0.
    return s[0]*np.sum((s/s[0])**r)**(1./r)
def mix(d,h):
    e,V=eigh(f.sp.ising(d,h))
    M=V.T@((d-2*np.array([z.bit_count() for z in range(1<<d)]))[:,None]*V)
    w=e[:,None]-e[None,:]
    eta=.27
    chi=f.cut(2*abs(w/eta)-3)
    D=f.cut(w/eta)*M
    A=(1-chi)*D
    letters=(M,chi*M,D,A,A.T)
    gen=np.random.default_rng(d*4096+int(h*100))
    count=0
    for beta,q in ((.7,.08),(2.,.03)):
        gamma=np.exp(-beta*(e-e.min()))
        gamma/=gamma.sum()
        X=gen.normal(size=(len(e),5))+1j*gen.normal(size=(len(e),5))
        X/=np.linalg.norm(X)
        rho=X@X.conj().T
        cost=safe_schatten((gamma[:,None]*gamma[None,:])**(-q)*rho,1/(1-2*q))
        assert cost>=1-1.e-9
        for p in (1,2,3,4,6,9,17):
            for it in range(8):
                ids=gen.integers(len(letters),size=p)
                if it<=1:ids[:]=3+it
                direct=np.eye(len(e))
                product=np.eye(len(e))
                r=p/q
                control=1.
                for j,u in enumerate(ids):
                    B=letters[u]
                    s=beta*q*(j+.5)/p
                    C=(gamma[:,None]*gamma[None,:])**(.5/r)*np.exp(s*w)*B
                    product=product@C
                    direct=direct@B
                    control*=safe_schatten(C,r)
                target=direct*gamma[None,:]**q
                assert np.linalg.norm(product-target)<2.e-9*max(1.,np.linalg.norm(target))
                value=np.linalg.norm(direct@X)**2
                a=safe_schatten(target,1/q)
                assert value<=(1+1.e-8)*cost*a*a+1.e-10
                assert a<=(1+1.e-8)*control+1.e-10
                count+=1
    return count
def trial(d,h):
    H=f.sp.ising(d,h)
    e,V=eigh(H)
    v=V[:,-1]
    z=1-2*((np.arange(1<<d)[:,None]>>np.arange(d))%2)
    c=0
    for l in range(1,d//2+1):
        for offset in range(l,d-l+1):
            a=z[:,:l].mean(axis=1)
            b=z[:,offset:offset+l].mean(axis=1)
            x=a*b
            u=(v*v)@(a*a)
            w=(v*v)@(b*b)
            assert (v*v)@(x*x)>=u*w-1.e-9
            cost=(x*v)@(e[-1]*(x*v)-H@(x*v))
            assert -1.e-9<=cost<=4*h/l+1.e-8
            y=v*(1+x)
            y/=np.linalg.norm(y)
            for lam in (.007,.81,4.):
                G=H+np.diag(lam*l*l*x)
                A,W=eigh(G,subset_by_index=[len(v)-1,len(v)-1])
                peak=W[:,-1]
                assert y@(G@y)>=e[-1]+lam*l*l*u*w/4-4*h/l-1.e-8
                assert peak**2@x>=u*w/4-4*h/(lam*l**3)-1.e-8
                assert peak**2@x>=(v*v)@x-1.e-8
                c+=1
    return c
def swap(d,h):
    e,V=eigh(f.sp.ising(d,h))
    a,b=len(e)//4,3*len(e)//4
    Y=np.outer(V[:,a],V[:,b])
    start=e[a]+e[b]
    x=(e[a]+e[b])/2
    # Across a single-site exchange the change of a half-line projection
    # is bounded by its strip mass plus the sum of both far matrix norms.
    base=V.T@Y@V
    last=0.
    total=0.
    for k in range(d):
        width=(e[b]-e[a])/3
        strip=np.linalg.norm(base[abs(e-x)<=width])
        perm=np.arange(len(e)**2)
        delta=((perm^(perm>>d))>>k)&1
        perm=perm^(delta<<k)^(delta<<(d+k))
        U=np.kron(V,V)
        S=U.T@U[perm]
        levels=np.repeat(e,len(e))
        above=levels>x
        jump=np.linalg.norm(S[np.ix_(above,levels<x-width)],2)
        jump+=np.linalg.norm(S[np.ix_(~above,levels>x+width)],2)
        Y=Y.ravel()[perm].reshape(Y.shape)
        base=V.T@Y@V
        now=np.linalg.norm(base[e>x])
        assert now<=last+strip+jump+1.e-8
        last=now
        total+=strip+jump
        spread=np.linalg.norm((e[:,None]+e[None,:]-start)*base)
        assert spread<=4*sum(j**(-1.5) for j in range(1,d))+1.e-8
    assert abs(last-1)<1.e-8 and total>=1-1.e-8
    assert abs(abs(base[b,a])-1.)<1.e-8
    return d
if __name__=="__main__":
    grid=(.25,.63,1.)
    print("Mixed ordered products",sum(mix(d,h) for d,h in itertools.product((3,4,5),grid)))
    print("Block trial inequalities",sum(trial(d,h) for d,h in itertools.product((4,5,6),grid)))
    print("Two-copy exchange steps",sum(swap(d,h) for d,h in itertools.product((2,3,4),grid)))
