"""Finite checks for the score comparison. Only NumPy and the standard library."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, mass, chain, dag, tensor, gibbs, projection, argparse, store
from itertools import product

def profiles(strings,x,a,widths):
    # Physical positions start at 1. The last index contains the individual spins.
    j=np.arange(1,a+1)
    cols=[]
    for i in widths:
        r=np.arange(i,4*i+1)
        m=(i**1.5/(x+r[:,None]-j)**2.5)@strings[:,:a].T
        cols.append(np.sum(m**2)/i)
    return np.array(cols)

def scores():
    yield "run d distance F prefix G shift_error absolute_bound payment slack".split()
    rng=np.random.default_rng(271468)
    widths=2**np.arange(7)
    z=193
    for k in range(12):
        sig=rng.choice([-1.,1.],size=(2,z),p=[k/12,1-k/12])
        fs=profiles(sig,z,z,widths)
        for r,d in enumerate(widths):
            y=z+rng.integers(d,4*d+1)
            gy=profiles(sig,y,z,widths)
            diff=abs(gy.sum()-fs[r+1:].sum())
            bound=abs(gy[:r+1]).sum()+abs(gy[r+1:]-fs[r+1:]).sum()
            assert diff<=bound+1e-12
            cut=2**int(np.ceil(np.log2(4*np.sqrt(d))))
            # Check all integers in the column average, even if ineligible.
            j=np.arange(1,z+1)
            a=d**1.5/(z+np.arange(d,4*d+1)[:,None]-j)**2.5
            clipped=a[:,:z-cut]@sig[:,:z-cut].T
            c=np.sum(clipped**2)/d
            slack=2*fs[r]+2*2*(3*d+1)*(cut/d)**2/d-c
            assert slack>=-1e-11
            yield k,d,y-z,fs.sum(),fs[:r+1].sum(),gy.sum(),diff,bound,c,slack

def thermal():
    yield "h beta time grid path_defect completeness noncommutator score suffix_cost thermal_error".split()
    n=4
    spins=1-2*((np.arange(2**n)[:,None]>>np.arange(n-1,-1,-1))%2)
    for h,beta in product([.61,1.19],[.17,.74]):
        ops,J,F=chain(n,2.5,h)
        H=sum(J.values())+sum(F)
        E,U=np.linalg.eigh(H)
        v=ops[0][1]@gibbs(H,beta)
        eye=np.eye(H.size)
        P={}
        err=[]
        for j in (1,2,3):
            Q,e,_,_=projection(n,J,F,range(j),beta,24)
            P[j]=Q@dag(Q)
            err.append(e)
        comm=norm(P[2]@P[3]-P[3]@P[2])
        assert comm>1.e-9
        coeff=(5-np.arange(1,n+1))**(-2.5)
        col=np.repeat(spins[:,2:]@coeff[2:],2**n)
        tail=norm(col[:,None]*P[2],2)
        pp=[np.array([profiles(np.stack([a,b]),z,z,[1,2]).sum() for a,b in product(spins,repeat=2)]) for z in (1,2,3)]
        for q in range(4):
            def tree(labels,r,A):
                if len(labels)==1: return {labels[0]:A}
                # Cross the only boundary between children at this level.
                l=[z for z in labels if (z+q)//r==(labels[0]+q)//r]
                if len(l)==len(labels): return tree(l,r//2,A)
                u=labels[len(l):]
                B=P[u[0]]@A
                return {**tree(l,r//2,B),**tree(u,r//2,A-B)}
            T=tree(list(range(4)),4,eye)
            e=norm(sum(dag(a)@a for a in T.values())-eye)
            assert e<1e-10
            for t in (0.,.36,2.):
                ut=(U*np.exp(1j*t*E))@dag(U)
                x=(ut@v@dag(ut)).ravel()
                a={z:A@x for z,A in T.items()}
                defect=abs(sum(mass(y) for y in a.values())-1.)
                assert defect<1e-11
                score=sum(np.dot(s,abs(a[z])**2) for z,s in enumerate(pp,1))
                yield h,beta,t,q,defect,e,comm,score,tail,max(err)

def tilt():
    yield "seed terms mixed_error factor_error truncated_error bound_ratio tilt_norm".split()
    rng=np.random.default_rng(210)
    for seed in range(8):
        nr,nc=20,29
        f=rng.uniform(size=(7,nr))
        g=rng.uniform(size=(7,nc))
        F=f.sum(0)
        G=g.sum(0)
        V=rng.normal(size=(nr,nc))/10
        V=V*np.exp(-abs(F[:,None]-G))
        diff=lambda j,X:f[j][:,None]*X-X*g[j]
        for m in range(1,8):
            s=.14
            x=V.copy()
            y=V.copy()
            for j in range(m): x=diff(j,x)
            for j in reversed(range(m)): y=diff(j,y)
            D=F[:,None]-G
            T=np.exp(s*D)*V
            B=np.diag(np.exp(s*F))@V@np.diag(np.exp(-s*G))
            Z=V.copy()
            series=V.copy()
            for k in range(1,19):
                Z=s/k*sum(diff(j,Z) for j in range(7))
                series+=Z
            ratio=norm(x,2)/(2**(m-1)*min(norm(diff(j,V),2) for j in range(m)))
            assert ratio<=1+1e-10 and max(norm(x-y),norm(B-T),norm(series-T))<1e-10
            yield seed,m,norm(x-y),norm(B-T),norm(series-T),ratio,norm(T,2)

def blocks():
    yield "seed r count norm_loss diagonal_bound min_drop max_drop paid high_mass low_mass".split()
    rng=np.random.default_rng(1704)
    for seed in range(14):
        F=np.arange(261)+rng.uniform(size=261)
        for r in [16,32,64,128]:
            fin=rng.uniform(2*r,260,70)
            prefix=rng.uniform(r,2*r,len(fin))
            G=fin-prefix+rng.uniform(-.6,.6,len(fin))
            dist=np.floor(F[:,None])-np.floor(G)
            V=rng.normal(size=dist.shape)*np.exp(-.8*abs(dist))
            L=int(np.ceil(1.5*np.log(2+r)))
            active=abs(dist)<=L
            loss=norm(V*(~active),2)
            bound=0.
            for k in np.unique(dist[~active]):
                # One output coordinate per integer part in this fixture.
                z=V*(dist==k)
                bound+=np.sqrt(np.max(np.sum(z*z,axis=1)))
            delta=fin[None,:]-F[:,None]
            assert loss<=bound+1e-10 and np.all((delta[active]>=r/2)&(delta[active]<=3*r))
            c=130.
            high=fin>c+r/4
            assert np.all(prefix[high]<8*(fin[high]-c))
            assert not np.any(active[F>c-r/4][:,~high])
            increments=rng.uniform(0,1,4096)
            p=np.cumsum(increments)
            paid=increments[(p>=r)&(p<2*r)].sum()
            assert paid<=2*r
            yield seed,r,active.sum(),loss,bound,delta[active].min(),delta[active].max(),paid,high.sum(),(~high).sum()

def example():
    yield "N exponent H v mass_cost product_error adjacent_error early_norm".split()
    k=np.arange(-72,73)
    amp=np.zeros_like(k,dtype=float)
    amp[1:-1]=np.exp(-1/(1-(k[1:-1]/72)**2))
    amp/=norm(amp)
    x=np.linspace(2,3,2049)
    t=(x-2.5)/.5
    f=np.zeros_like(x)
    f[1:-1]=np.exp(-1/(1-t[1:-1]**2))
    df=np.zeros_like(x)
    df[1:-1]=-4*t[1:-1]*f[1:-1]/(1-t[1:-1]**2)**2
    mean=lambda a: a.sum()/2048/(2*np.pi)
    f1=2*mean(f*np.cos(x))
    assert f1<0
    # One adjacent pair at the center of the sweep. Factor g(0)^2 is dropped.
    a=1j*amp[72]-amp[73]*np.exp(1j*x)
    b=1j*amp[72]-amp[73]*np.exp(-1j*x)
    early=norm(np.exp(1j*x[:,None]*k)@amp)/np.sqrt(len(x))
    for N in (4,16,64,256,1024,4096,16384,65536):
        for power in (0,1,2):
            j=np.arange(1,N+1,dtype=float)
            q=j*(1+np.log1p(j))**power
            H=sum(1/q)
            p=1/(2*np.sqrt(H)*q)
            center=np.sqrt(1-mass(p))
            v=center*sum(p)
            A=(a+b)/2
            B=(a-b)/(2j)
            value=2*mean((1j*np.conj(B)*2*df*A).real)*sum(p)*center
            direct=-v*mean(df*(abs(a)**2-abs(b)**2))
            adjacent=-2*v*f1*amp[72]*amp[73]
            assert max(abs(value-adjacent),abs(value-direct),abs(np.dot(p*p,q)-.25))<1e-10
            yield N,power,H,v,np.dot(p*p,q),abs(value-direct),abs(value-adjacent),early

def recovery():
    yield "h n pattern t field_mean true_mean taylor_error remainder_ratio variance_mgf min_mgf_slack filter_mass diag_lower difference_error imaginary_error hermitian_error primitive_ratio".split()
    for n,h in product([4,6,8],[.58,1.17]):
        ops,J,F=chain(n,2.5,h)
        H=sum(F)+sum(J.values())
        E,U=np.linalg.eigh(H)
        i=max(2,n//2)
        c=i**1.5/(n+i-np.arange(1,n+1))**2.5
        observable=sum(a*z[2] for a,z in zip(c,ops)).diagonal().real
        strength=max(sum(abs(j-k)**(-2.5) for j in range(n) if j!=k) for k in range(n))
        for b in (0,1):
            signs=(-1)**(b*np.arange(n))
            psi=tensor([np.array([1,1j*e])/np.sqrt(2.) for e in signs])
            coeff=dag(U)@psi
            p=abs(coeff)**2
            diff=E[:,None]-E[None,:]
            # A triangular time density is used here for the normalization test.
            filt=np.sinc(.04*diff/(2*np.pi))**2
            mass_f=np.dot(p,(filt**2)@p)
            bins=np.floor(E)
            lower=.25*p@((bins[:,None]==bins)@p)
            assert mass_f>=lower
            # Symmetric differences and a nonzero annulus in the real H basis.
            Zf=filt*np.outer(coeff,coeff.conj())
            Zf-=Zf.conj()
            s=.08
            Z0=Zf-.5*(np.exp(1j*s*diff)*Zf+np.exp(-1j*s*diff)*Zf)
            derror=norm(Z0-(1-np.cos(s*diff))*Zf)
            lo=.35
            Z0*=((abs(diff)>=lo)&(abs(diff)<=9))
            assert norm(Z0)>1.e-10
            Z0/=norm(Z0)
            imerr=norm(Z0.real)
            herr=norm(Z0-dag(Z0))
            assert max(derror,imerr,herr)<1.e-9
            for t in (-.16,-.04,.04,.16):
                prob=abs(U@(np.exp(1j*t*E)*coeff))**2
                mean=prob@observable
                mu=-np.sin(2*h*t)*np.dot(signs,c)
                bound=2*h*strength*sum(c)*t**2
                # Integrated field comparison for the first moment.
                ratio=abs(mean-mu)/bound
                slack=[]
                for s in (-i,-.5,.5,i):
                    m=np.log(prob@np.exp(s*(observable-mu)))
                    # Local similarity bound for a single rotated Z commutator.
                    cost=2*h*strength*sum(c)*np.exp(2*abs(s)*max(c))*abs(s)*t*t
                    slack.append(cost+.5*s*s*np.dot(c,c)-m)
                assert ratio<1+1.e-9 and min(slack)>=-1e-10
                z=np.divide(np.expm1(1j*t*diff),1j*diff,out=np.full_like(diff,t,dtype=complex),where=abs(diff)>0)
                primitive=norm(z*Z0)*lo/2
                assert primitive<=1+1e-12
                yield h,n,b,t,mu,mean,abs(mean-mu),ratio,np.dot(c,c),min(slack),mass_f,lower,derror,imerr,herr,primitive

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--tables",nargs="+")
    args=parser.parse_args()
    for source in (scores,thermal,tilt,blocks,example,recovery):
        if not args.tables or source.__name__ in args.tables:
            store(source.__name__,source(),args.save)
