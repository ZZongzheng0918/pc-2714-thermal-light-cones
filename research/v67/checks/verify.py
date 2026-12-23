"""Direct finite checks of the frequency sweeps. No exponent fitting."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, chain, dag, norm, mass, gibbs, projection, store, argparse
from itertools import product
from math import pi

def rule(n,L):
    x,w=np.polynomial.legendre.leggauss(n)
    return (x+1)*L/2,w*L/2

def Hdata(n,h,beta):
    ops,J,F=chain(n,2.5,h)
    H=sum(J.values())+sum(F)
    O=gibbs(H,beta)
    E,S=np.linalg.eigh(H)
    lam=E[:,None]-E[None,:]
    return H,O,ops,J,F,S,lam

def matrices(h,beta):
    H,O,ops,J,F,S,lam=Hdata(3,h,beta)
    m=len(H)
    U=np.kron(S,S.conj())
    P=[]
    for i in (1,2):
        Q,_,_,_=projection(3,J,F,range(i),beta,36)
        P.append(Q@dag(Q))
    A=2*np.eye(H.size)-sum(P)
    A=dag(U)@A@U
    x=(dag(S)@ops[0][1]@O@S).ravel()
    z=(dag(S)@ops[0][2]@O@S).ravel()
    e=lam.ravel()
    assert norm(x-1j*e*z/(2*h))<1.e-11
    return e,x,z,A


a0=.027
def tri(x):
    return np.maximum(1-abs(x)/a0,0.)/a0

# g is the convolution of the triangular filter and a compact smooth density.
nodes,mweights=rule(64,.044)
nodes-=.022
mweights*=np.exp(-2/(1-(nodes/.022)**2))
mweights/=sum(mweights)
def g(z):
    z=np.asarray(z)
    a=np.zeros(z.shape)
    nz=abs(z)<.05
    a[nz]=tri(z[nz,None]-nodes[None,:])@mweights
    return a

def changes(x,tol=0.):
    s=np.sign(x[abs(x)>tol])
    return int(np.sum(s[1:]*s[:-1]<0))

def ordered():
    yield "h beta S u base opposite remainder direct_error identity_error min_weight".split()
    for h,beta in product((.51,1.25),(.13,.86)):
        e,x,z,A=matrices(h,beta)
        e=e.real
        mask=(abs(e)>.1)&(abs(x)>1.e-10)
        e=e[mask]
        x=x[mask]
        A=A[mask][:,mask]
        J=1j*((np.exp(1j*(e[None,:]-e[:,None]))-1)*A).imag
        B=lambda p,r:-2*np.vdot(p,J@r).imag
        signal=-2*(x[:,None].conj()*J*x[None,:]).imag
        i,j=np.where(e[:,None]<e[None,:]-.1)
        keep=np.argsort(abs(signal[i,j]))[-16:]
        for l,r in zip(i[keep],j[keep]):
            S=1/(e[r]-e[l])
            u=S*e[l]
            t=S*e-u
            p,q=g(t),g(t-1)
            c=B(p*x,q*x)
            H=4.
            # A flat-top cutoff with a linear taper is enough for the finite identity.
            cut=np.minimum(1.,np.maximum(0.,2-abs(t/H)))
            cg=2/a0**2
            sel=e[:,None]<e[None,:]
            A0=p[:,None]*q[None,:]-p[None,:]*q[:,None]
            A1=cg*(t[None,:]-t[:,None])*cut[:,None]*cut[None,:]-A0
            assert np.min(A1[sel])>=-1.e-10
            ref=np.sum((signal*A0)[sel])
            dual=np.sum((signal*A1)[sel])
            broad=cg*B(cut*x,t*cut*x)
            assert abs(c-ref)<1.e-8 and abs(c+dual-broad)<1.e-8
            yield h,beta,S,u,c,dual,broad,abs(c-ref),abs(c+dual-broad),np.min(A1[sel])

def physical():
    """One genuine receiver. Work with implicit range maps instead of a 65536-square matrix."""
    yield "S u diagonal determinant_error reverse_error transform_error residual current absolute".split()
    n=8
    h,beta=.82,.12
    H,O,ops,J,F,S,lam=Hdata(n,h,beta)
    worst=[]
    def make_cut(i):
        G,root,err=projection(n,J,F,range(i),beta,steps=10,factors=True)
        a=2**i
        b=len(root)
        def lift(v):
            return G@np.kron(v,root)@dag(G)
        def restrict(v):
            z=(dag(G)@v@G).reshape(a,b,a,b)
            return np.einsum("iajb,ab->ij",z,root.conj())
        def P(v):
            # Conjugate gradients for the normal equations of one range map.
            t=restrict(v)
            sol=np.zeros_like(t)
            r=t.copy()
            p=r.copy()
            for _ in range(22):
                if norm(r)<1.e-11:
                    break
                u=restrict(lift(p))
                step=mass(r)/np.vdot(p,u).real
                sol+=step*p
                new=r-step*u
                p=new+mass(new)/mass(r)*p
                r=new
            ans=lift(sol)
            residue=norm(restrict(v-ans))
            worst.append(residue)
            assert residue<1.e-9
            return ans
        assert norm(P(O)-O)<1.e-9
        return P
    P3,P5,P6=[make_cut(i) for i in (3,5,6)]
    # The physical cuts are 5,6,7,8 with formal left label 4. Use z=5.
    # q=0, d=1, p=2, physical y=8. Only the g=1 receiver term remains.
    # The far part of the column keeps site 1. The g>=2 prefix is outside.
    sign=ops[0][2].diagonal().real
    y=ops[-1][2].diagonal().real
    def leaf(v):
        t=P6(v)
        return t-P5(t)
    def channels(v):
        a=leaf(v)
        q=v-P6(v)
        left=leaf(P3(y[:,None]*q))
        right=leaf(P3(q*y))
        b=4*(sign[:,None]*left-right*sign)/7**2.5
        return np.stack([a.ravel(),b.ravel()])

    vec=dag(S)@ops[0][1]@O@S
    vec[(abs(lam)<.1)|(abs(lam)>10.)]=0
    # Use a noninitial leaf and two windows of the very same vector.
    for size,u in ((.48,.65),(.61,.81),(.73,.94),(.92,1.25)):
        def read(mul):
            return channels(S@(vec*mul)@dag(S))
        t=size*lam-u
        p,q=g(t),g(t-1)
        assert np.max(p*q)==0.
        L,R=read(p),read(q)
        current=lambda v:(1j*v[1].conj()*v[0]).real
        C=current(L+1j*R)
        dual=current(R+1j*L)
        diag=max(np.max(abs(current(L))),np.max(abs(current(R))))
        pred=(R[1].conj()*L[0]-L[1].conj()*R[0]).real
        raw=current(read(p+1j*q))
        e1,e2,e3=norm(pred-C),norm(C+dual),norm(C-raw)
        assert max(e1,e2,e3,diag)<2.e-8
        yield size,u,diag,e1,e2,e3,max(worst),C.sum(),abs(C).sum()

def sweeps():
    yield "seed branches side orientation lines changes recovery_error interp_error".split()
    for seed in range(10):
        gen=np.random.default_rng(6700+seed)
        for count in (12,28,54):
            e=np.r_[.008,.99,gen.uniform(-11,11,count)]
            # Exact replicated columns probe the order of grouping at degeneracies.
            e=np.r_[e,e[-3:]]
            A=gen.standard_normal((len(e),len(e)))
            A-=A.T
            x=gen.normal(size=len(e))
            p=g(e)*x
            r=g(e-1)*x
            C=p@A@r
            for side,s in product((0,1),(-1,1)):
                a=s if side==0 else -s
                coeff=(p@A)*x if side==0 else (A@r)*x
                u=s*(e-side)
                def response(t):
                    return tri(u[None,:]-t[:,None])@coeff
                calc=response(a+nodes)@mweights
                cuts=np.unique(np.clip(np.r_[4.,10.,u-a0,u,u+a0],4,10))
                tests=gen.uniform(4,10,91)
                val=response(cuts)
                j=changes(val,1.e-6)
                occ=len(np.unique(u[(u>=4-a0)&(u<=10+a0)&(coeff!=0)]))
                ip=np.max(abs(np.interp(tests,cuts,val)-response(tests)))
                assert j<=3*occ+1 and abs(calc-C)<1.e-9 and ip<1.e-9
                yield seed,count,side,s,occ,j,abs(calc-C),ip

def roots():
    yield "H L inner count flip slope max_log min_core sign_errors scaled_degree".split()
    # Logarithms retain sign information even where the factors are very small.
    for H,number in product((2.,3.,5.,8.),(1,4,11)):
        L=H**5*number
        r=L/H**4
        if r<4:
            continue
        for tight,flip in product((0,1),(0,1)):
            if tight:
                t=1.7*r+1.e-8*np.arange(number)
            else:
                t=np.geomspace(1.04*r,.92*L,number)
            slope=sum(1/t)
            j=int(np.ceil(L*slope/2))
            assert -1.e-13<=2*j/L-slope<=2/L+1.e-13
            x=np.r_[np.linspace(-.995*L,.99999*r,4096),np.linspace(-2,2,512)]
            logp=np.log1p(-x[:,None]/t[None,:]).sum(axis=1)+2*j*np.log1p(x/L)
            assert (logp<=2+1.e-9).all()
            weights=(1-x/r)**flip*np.exp(logp)
            grid=np.r_[np.linspace(1.0001*r,L,706),(t[1:]+t[:-1])/2]
            coef=(1-grid/r)**flip*np.prod(1-grid[:,None]/t[None,:],axis=1)
            wanted=(-1.)**(flip+np.sum(grid[:,None]>t[None,:],axis=1))
            errs=np.sum(coef*wanted<0)
            assert errs==0 and np.min(weights[abs(x)<=2])>.01
            yield H,L,r,number,flip,slope,max(logp),min(weights[abs(x)<=2]),errs,(number+flip+2*j)*H/L

def cutoff():
    yield "size m phase flip target_error window_l2 mass sign_error".split()
    # Finite, rescaled illustration of the Chebyshev construction.
    # The bump and degrees here are chosen to resolve the grid. The asymptotic
    # bandwidth and the extension to infinity are proved analytically.
    for size,m,phase,flip in product((16.,24.),(160,320,640,1280,2560),(-1,1),(0,1)):
        r=4.
        roots=np.array([4.32,4.83,4.83001])
        j=int(np.ceil(np.sum(1/roots)*size/2))
        def factor(x):
            return ((1-x/r)**flip*np.prod(1-x[:,None]/roots[None,:],axis=1)
                    *(1+x/size)**(2*j)*np.sinc(x/(size*pi))**(4*m))
        def f(x):
            return np.exp(1-1/np.maximum(1.e-60,1-((x-phase)/.63)**2))
        num=8192
        th=np.arange(num)*2*pi/num
        x=.5*(r-size)+.5*(r+size)*np.cos(th)
        keep=abs(x-phase)<.63
        F=np.zeros_like(x)
        F[keep]=f(x[keep])/np.sqrt(factor(x[keep]))
        # An even cutoff taper. The printed values assess only finite errors.
        n=np.arange(m+1)
        dil=np.clip(2*n/m-1,0,1)
        cutoff=1-10*dil**3+15*dil**4-6*dil**5
        c=2*np.fft.rfft(F).real[:m+1]*cutoff/num
        c[0]*=.5
        xx=np.linspace(-size,r,2401)
        poly=np.polynomial.chebyshev.chebval((2*xx+size-r)/(size+r),c)
        val=factor(xx)*poly**2
        # A large inverse sinc near the target can cause severe ill-conditioning
        # in double precision. Test the compensated polynomial at grid resolution.
        error=abs(f(xx)**2-val)
        outside=np.linspace(r,size,243)
        check=factor(outside)*(-1)**flip*np.prod(1-outside[:,None]/roots[None,:],axis=1)
        assert check.min()>=-1.e-12 and val.min()>=-1.e-12
        assert max(error)<.4
        yield size,m,phase,flip,max(error),np.sqrt(np.mean(error**2)),np.mean(val)*(size+r),max(0.,-min(check))

def translation():
    yield "widths K v carrier_fraction current exact_error phase_error entry_error receiver_ratio early_norm displacement_gap".split()
    x,d=rule(144,1.)
    x+=2.
    d/=2*pi
    z=2*(x-2.5)
    f=np.exp(1-1/(1-z**2))
    df=-4*z*f/(1-z**2)**2
    first=2*np.sum(d*f*np.cos(x))
    assert first<0
    for N,K in product((3,7,16,32),(8,16,32,64)):
        v=np.log(2+N)
        S=4*K
        n=S*v
        j=np.arange(-K,K+1)
        psi=np.exp(-1/np.maximum(1.e-60,1-(j/K)**2))
        psi/=norm(psi)
        eta=1j*psi
        V=np.exp(1j*x[:,None]*j[None,:])
        A=2*n*(dag(V)@((d*f)[:,None]*V)).real
        J=-2j*v*(dag(V)@((d*df)[:,None]*V)).imag
        phase=np.exp(1j*(1+j/S))
        D=phase.conj()[:,None]*A*phase[None,:]-A
        assert np.max(abs(np.diag(J,1)-1j*v*first))<1.e-10
        tau=np.linspace(-.5,.5,29)
        early=V@(eta[:,None]*np.exp(1j*j[:,None]*tau))
        early_norm=np.sqrt(np.max(d@(abs(early)**2)))
        for u in (-.017,0.,.013):
            w=g(np.array([u]))[0]
            signal=-2*w**2*np.sum(psi[:-1]*psi[1:]*np.diag(J,1).imag)
            ref=-2*w**2*v*first*np.dot(psi[:-1],psi[1:])
            # One matrix column for each adjacent carrier, as the two
            # disjoint filters meet exactly one pair of integer modes.
            vec=w*(np.diag(eta)[:,:-1]+1j*np.diag(eta)[:,1:])
            a=V.real@vec
            b=V.imag@vec
            chan=np.sum((4*d*df)[:,None]*(1j*(v*b/N).conj()*a).real)
            direct=np.vdot(vec,J@vec).real
            ratio=(v*v/N)*(d@np.sum(abs(b)**2,axis=1))/mass(vec)
            assert signal>0 and chan>0 and ratio<=v*v/N+1.e-10
            assert max(abs(signal-ref),abs(signal-N*chan),abs(signal-direct))<1.e-8
            yield N,K,v,u,signal,abs(signal-ref),abs(signal-N*chan),abs(signal-direct),ratio,early_norm,norm(D-J,2)
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--tables",nargs="+")
    args=parser.parse_args()
    for source in (ordered,physical,sweeps,roots,cutoff,translation,):
        if not args.tables or source.__name__ in args.tables:
            store(source.__name__,source(),args.save)
