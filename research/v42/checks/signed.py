"""Test the signed cell formula by an independent full matrix quadrature."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,gibbs

def cell():
    yield "left right h beta window profile exact direct_error unsigned signed_change wrong_weight_error".split()
    nodes,weights=np.polynomial.legendre.leggauss(72)
    rng=np.random.default_rng(4201)
    for n,m in ((2,1),(2,2),(2,3),(3,2)):
        for h in (.43,1.17):
            A,b,f=chain(n,2.5,h)
            H=sum(f)+sum(b.values())
            C,c,g=chain(m,2.5,h)
            K=sum(g)+sum(c.values(),np.zeros_like(g[0]))
            e,V=np.linalg.eigh(H)
            a,Q=np.linalg.eigh(K)
            S=sum((n+2-i)**(-2.5)*op[2] for i,op in enumerate(A))
            O=sum(op[2] for op in C)/np.sqrt(m)
            S0=dag(V)@S@V
            O0=dag(Q)@O@Q
            delta=e[:,None]-e[None,:]
            nu=a[:,None]-a[None,:]
            for beta in (.35,1.3):
                R=gibbs(K,beta)
                p=np.exp(-beta*(a-a.min()))
                p/=p.sum()
                mu=abs(O0)**2*p
                for T in (.12,.77,2.4):
                    for profile in (0,1,2):
                        Y=gibbs(H,beta)
                        if profile==1:
                            Y=A[0][0]@Y
                        if profile==2:
                            Y=rng.normal(size=H.shape)+1j*rng.normal(size=H.shape)
                            Y/=norm(Y)
                        bare=dag(V)@Y@V
                        exact=unsigned=wrong=0.
                        for w,r in zip(mu.flat,nu.flat):
                            L=np.sinc(T*(delta+r)/np.pi)*S0
                            left=L@bare
                            right=bare@L
                            q=np.exp(-beta*r/2.)
                            exact+=w*norm(left-q*right)**2
                            unsigned+=w*(norm(left)**2+norm(q*right)**2)
                            wrong+=w*norm(left-right)**2
                        point=np.kron(Y,R)
                        total=np.zeros_like(point)
                        for u,z in zip(nodes*T,weights/2):
                            L=V@(S0*np.exp(1j*u*delta))@dag(V)
                            B=Q@(O0*np.exp(1j*u*nu))@dag(Q)
                            interaction=np.kron(L,B)
                            total+=z*(interaction@point-point@interaction)
                        err=abs(norm(total)**2-exact)
                        assert err<5e-11 and exact<=2*unsigned+1e-12
                        yield n,m,h,beta,T,profile,exact,err,unsigned,(exact-unsigned)/unsigned,abs(exact-wrong)

def fourier():
    yield "j time bins support heavy_count mass ratio light_ratio".split()
    rng=np.random.default_rng(4202)
    for j in (2,4,8,16,32,64):
        for T in (.8,2.,11.,53.):
            for support in (8,40,120):
                atoms=rng.normal(size=support)
                weights=rng.exponential(size=support)
                weights/=weights.sum()
                ids=np.floor(atoms*T).astype(int)
                bins,idx=np.unique(ids,return_inverse=True)
                mass=np.bincount(idx,weights=weights)
                heavy=mass>j**(-1.5)
                assert sum(heavy)<=j**1.5+1e-10
                # v is piecewise constant on 23 equal subintervals of [-T,T].
                p=23
                v=rng.normal(size=(p,4))+1j*rng.normal(size=(p,4))
                centers=T*((2*np.arange(p)+1)/p-1)
                values=np.exp(1j*atoms[:,None]*centers)@v/p*np.sinc(atoms[:,None]*T/p/np.pi)
                energy=norm(v)**2/p
                diag=weights*np.sum(abs(values)**2,axis=1)
                ratio=diag.sum()/max(mass)/energy
                light=diag[~heavy[idx]].sum()*j**1.5/energy
                assert max(ratio,light)<4*np.pi+1e-9
                yield j,T,len(bins),support,sum(heavy),max(mass),ratio,light

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("cell",cell(),a.save)
    store("fourier",fourier(),a.save)
