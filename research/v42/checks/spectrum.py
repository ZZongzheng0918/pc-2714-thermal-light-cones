"""Finite spin spectra, moment sum rules and Pauli coefficients in note 42."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,tensor,I,Y,Z
from math import factorial

def measures():
    yield "sites h J beta mass peak_01 peak_001 db_err sumrule_err second_err gram_min".split()
    for n in range(2,10):
        k=np.arange(2**n)
        z=1.-2*((k[:,None]>>np.arange(n))&1)
        diag=sum(z[:,i]*z[:,j]*(j-i)**(-2.5) for j in range(n) for i in range(j))
        x=np.zeros((len(k),len(k)))
        sy=np.zeros_like(x,dtype=complex)
        for i in range(n):
            x[k^(1<<i),k]=1.
            sy[k^(1<<i),k]=1j*z[:,i]
        for h,J in ((.4,1.),(.82,1.),(1.5,.65)):
            H=h*x+np.diag(J*diag)
            e,V=np.linalg.eigh(H)
            freq=e[:,None]-e[None,:]
            B=V.T@((z.sum(axis=1)/n**.5)[:,None]*V)
            sx=(V*(x@V)).sum(axis=0)
            y2=(abs(sy@V)**2).sum(axis=0)/n
            order=freq.ravel().argsort()
            values=freq.ravel()[order]
            for beta in (.15,.73,1.4):
                p=np.exp(-beta*(e-e[0]))
                p/=p.sum()
                weights=B**2*p
                mass=weights.sum()
                db=norm(weights.T-np.exp(-beta*freq)*weights)
                fsum=abs((weights*freq).sum()+2*h*(sx@p)/n)
                second=abs((weights*freq**2).sum()-4*h*h*(y2@p))
                def peak(radius):
                    cumulative=np.r_[0.,np.cumsum((weights+weights.T).ravel()[order])]
                    return max(cumulative[np.searchsorted(values,values+2*radius,'right')]-cumulative[:-1])
                gram=np.array([[(weights*(freq/3.)**(i+j)).sum() for i in range(3)] for j in range(3)])
                gm=np.linalg.eigvalsh(gram)[0]
                p1,p2=peak(.1),peak(.01)
                assert max(fsum,db,second)<2e-10 and gm>-1e-10
                assert 0<p2<=p1+1e-10 and p1<=2*mass+1e-10
                yield n,h,J,beta,mass,p1,p2,db,fsum,second,gm

def stars():
    yield "n h J order root amplitude relative_error lower_ratio".split()
    for n in (3,4,5,6):
        for h,J in ((.42,1.),(.81,.73),(1.2,.94)):
            op,b,fields=chain(n,2.5,h)
            H=sum(fields)+J*sum(b.values())
            v=sum(a[2] for a in op)
            for j in range(1,n+1):
                lower=v
                v=H@v-v@H
                if j%2==0: continue
                for i in range(n):
                    targets=sorted([a for a in range(n) if a!=i],key=lambda a:(abs(i-a),a))[:j-1]
                    P=tensor([Y if a==i else Z if a in targets else I for a in range(n)])
                    value=np.vdot(P,v)/2**n
                    expected=-1j*(2**j)*h*factorial(j-1)*np.prod([J*abs(a-i)**(-2.5) for a in targets])
                    err=abs(value/expected-1)
                    smaller=abs(np.vdot(P,lower)/2**n/expected)
                    assert max(err,smaller)<1e-8
                    yield n,h,J,j,i,abs(expected),err,smaller

def bulk():
    # A finite analogue only. The theorem uses two different infinite-volume limits.
    yield "sites h beta window center thermal_bin block_norm gaussian_mass weighted_mass".split()
    for n in range(2,9):
        k=np.arange(2**n)
        z=1.-2*((k[:,None]>>np.arange(n))&1)
        diag=sum(z[:,i]*z[:,j]*(j-i)**(-2.5) for j in range(n) for i in range(j))
        x=np.zeros((len(k),len(k)))
        for i in range(n):
            x[k^(1<<i),k]=1.
        for h in (.43,1.17):
            e,V=np.linalg.eigh(h*x+np.diag(diag))
            gaps=e[:,None]-e[None,:]
            mean=V.T@((z.mean(axis=1))[:,None]*V)
            for beta in (.35,1.3):
                p=np.exp(-beta*(e-e.min()))
                p/=p.sum()
                weights=n*mean**2*(p[None,:]+p[:,None])
                for T in (1.,2.,4.,8.):
                    pos=np.floor(abs(gaps)*T).astype(int)
                    bins=np.bincount(pos.ravel(),weights.ravel())
                    center=(np.argmax(bins)+.5)/T
                    peak=max(bins)/2.
                    filter=np.exp(-.5*T**2*(gaps+center)**2)
                    res=norm(filter*mean,2)
                    mass=(filter*weights).sum()
                    assert res<1+1e-12 and mass>=np.exp(-1/8)*peak-1e-11
                    yield n,h,beta,T,center,peak,res,mass,mass*res**2

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("measures",measures(),a.save)
    store("stars",stars(),a.save)
    store("bulk",bulk(),a.save)
