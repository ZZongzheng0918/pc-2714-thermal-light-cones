"""Mixed displacement, common translated trees and a tracial receiver test."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse

def mixed():
    yield "n tilt spline_error leaf_mass_error discrepancy_slack moment_slack".split()
    rng=np.random.default_rng(271441)
    for n in (4,7,10,11,15,21,25,32):
        N=n+1
        def random(shape):
            return rng.normal(size=shape)+1j*rng.normal(size=shape)
        for tilt in (0.,.001,.02,.12):
            for _ in range(3):
                eye=np.eye(N)
                P=[0*eye]
                for j in range(1,N):
                    q=np.linalg.qr(eye[:,:j]+tilt*random((N,j))/N**.5)[0]
                    P.append(q@dag(q))
                P.append(eye)
                U=np.linalg.qr(random((N,N)))[0]
                X,Y=random((2,N))
                X,Y=X/norm(X),Y/norm(Y)
                Z=U@Y
                T=random((N,N))
                T=T+dag(T)
                T/=norm(T,2)
                bound=[2*norm(T,2)*norm(T@p-p@T,2) for p in P]
                sq=lambda x:norm(x)**2
                A=sum(eye-p for p in P[1:-1])
                exact=np.vdot(Z,A@(U@X))-np.vdot(Y,A@X)
                def groups(d,r):
                    edges=[0]+list(range(d-r%d,N,d))+[N]
                    return list(zip(edges,edges[1:]))
                def total(d,r):
                    D=np.array([P[h]-P[l] for l,h in groups(d,r)])
                    V=U@(D@X).T
                    W=(D@Z).T
                    return sum(c*(np.vdot(W[:,h:],V[:,:-h])-np.vdot(W[:,:-h],V[:,h:]))
                               for h,c in ((2,2),(3,1)))
                dif=np.diff(P,axis=0)
                V,W=U@(dif@X).T,(dif@Z).T
                value=np.vdot(W[:,1:],V[:,:-1])-np.vdot(W[:,:-1],V[:,1:])
                top=1
                while top<=n:
                    value+=sum(total(top,r) for r in range(top))
                    top*=2
                err=abs(exact-value)
                assert err<2e-11
                mass=0.
                slack=mslack=float('inf')
                for r in range(top):
                    tree={(0,N):X}
                    d=top
                    cost=delta=0.
                    while d>=1:
                        new={}
                        local=0.
                        for (l,h),v in tree.items():
                            m=l+(d-(l+r)%d)
                            if m>=h:
                                new[l,h]=v
                                continue
                            new[l,m]=P[m]@v
                            new[m,h]=v-new[l,m]
                            diff=P[m]@((P[h]-P[l])@X)-(P[m]-P[l])@X
                            local+=2*sq(diff)
                            cost+=bound[m]*sq(v)
                        assert list(new)==groups(d,r)
                        delta+=local**.5
                        error=sum(sq(v-(P[h]-P[l])@X) for (l,h),v in new.items())**.5
                        if len(new)>1: slack=min(slack,delta-error)
                        mass=max(mass,abs(sum(sq(v) for v in new.values())-1))
                        if len(new)>1: mslack=min(mslack,cost-abs(sum(sq(T@v) for v in new.values())-sq(T@X)))
                        tree=new
                        d//=2
                assert mass<2e-12 and min(slack,mslack)>-1e-11
                yield n,tilt,err,mass,slack,mslack

def receivers():
    # In the diagonal Pauli basis a tracial Z insertion toggles one bit.
    # Test the analysis sum and synthesis on a common far-left sector.
    yield "sites prefix analysis_mass replacement_error".split()
    rng=np.random.default_rng(4104)
    for n in range(7,15):
        k=np.arange(2**n)
        last=np.array([int(a).bit_length() for a in k])
        def project(m):
            return last<=m
        for a in range(0,n-5):
            z=rng.normal(size=k.shape)+1j*rng.normal(size=k.shape)
            z/=norm(z)
            mass=err=0.
            for y in range(1,n+1):
                perm=k^(1<<(y-1))
                g=1
                prev=np.zeros(k.shape,int)
                response=np.zeros(k.shape,int)
                while g<=2*n:
                    c=(y-1)//g*g
                    R=project(c+2*g).astype(int)-project(c-g)
                    response+=(R-prev)*project(c-4*g)[perm]
                    prev=R
                    g*=2
                mass+=norm(z*response)**2
                if y>a+5:
                    err+=norm((response-1)*(z*project(a))[perm])**2
            assert mass<=1+1e-12 and err<1e-20
            yield n,a,mass,err**.5

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("tree",mixed(),a.save)
    store("receivers",receivers(),a.save)
