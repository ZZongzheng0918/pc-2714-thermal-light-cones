"""Small finite tests for note 69. They do not estimate the endpoint."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, mass, chain, dag, tensor, gibbs, argparse, store, I, Y
from itertools import product, combinations

def near(x,y=0,tol=2e-9):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def gaps():
    # Scores normalized to B*=1. Include long flat regions and both endpoints.
    yield "case widths r active weighted left right rejected late".split()
    rng=np.random.default_rng(271469)
    for n in [128,1024,4096]:
        lists=[np.ones(n),np.zeros(n),rng.uniform(0,1,n),
               rng.integers(0,2,n),np.repeat([0.,1.,0.,1.],n//4),
               np.repeat([1.,0.,0.,1.],n//4)]
        for a,f in enumerate(lists):
            F=sum(f)
            R=np.cumsum(f)
            for r in (4,16,64,256,1024):
                H=(np.minimum(R,F-R)>=r)&(np.minimum(R,F-R)<2*r)
                l=sum(f[R<2*r])
                u=sum(f[F-R<2*r])
                assert l<=2*r+1e-9 and u<=2*r+1+1e-9
                assert sum(f[H])<=l+u+1e-9
                inds=np.where(H)[0]
                assert np.all(inds>=r-1)
                # Ideal shifted output contains exactly the remaining increments.
                assert np.all(F-R[H]>=r-1e-9)
                assert np.all(inds>=r//8)
                early=R[min(n-1,r//8)]
                fail=int(F>=r/2 and early>np.log(2+r))
                yield a,n,r,len(inds),sum(f[H]),l,u,fail,F-early

def products():
    yield "n length order norm_error adjoint_error sum_defects defect cost mismatch".split()
    rng=np.random.default_rng(693)
    for n in (4,8,16):
        for l in (2,5,12,32):
            x=rng.standard_normal(n)+1j*rng.standard_normal(n)
            x/=norm(x)
            zz=np.eye(n)
            ds=[]
            for j in range(l):
                a=rng.standard_normal(n)+1j*rng.standard_normal(n)
                a-=np.vdot(x,a)*x
                a=a/norm(a)+x/(l+1)
                ds.append(zz-.87*np.outer(a,a.conj())/mass(a))
            for order in (0,1,2):
                seq=[ds,ds[::-1],ds[::2]+ds[1::2]][order]
                z=zz
                total=0
                cost=0
                for d in seq:
                    total=total+z@(x-d@x)
                    cost+=norm(x-d@x)
                    z=z@d
                err=norm(x-z@x-total)
                ad=norm(x-dag(z)@x)
                near(err)
                assert ad<=cost+1e-10
                assert norm(z,2)<=1+1e-10
                yield n,l,order,err,ad,cost,norm(x-z@x),norm(z,2),norm(z-dag(z))

def schatten(A,p):
    return norm(np.linalg.svd(A,compute_uv=False),ord=p)

def triangles():
    yield "dimension copies strict p identity clipping probability compressed estimate root".split()
    rng=np.random.default_rng(697)
    for n,m,strict in product([5,12,21],[1,3],[0,1]):
        e=np.arange(n)//2
        a=np.tile(e,m)
        b=e+1
        X=rng.normal(size=(n*m,n))+1j*rng.normal(size=(n*m,n))
        X/=norm(X,2)
        gamma=np.exp(-.6*e)
        gamma/=sum(gamma)
        vec=np.linalg.qr(X[:n,:2])[0]
        E=vec@dag(vec)
        prob=np.real(np.trace(E@np.diag(gamma)))
        mask=(a[:,None]>b) if strict else (a[:,None]>=b)
        Z=X*mask
        err=norm(Z@dag(Z)-np.where(a[:,None]>=a,X@dag(Z),Z@dag(X)))
        near(err)
        target=norm((Z*np.sqrt(gamma))@E)
        for p in [4,8,16,32]:
            q=1/(.5-1/p)
            ratio=schatten(Z*gamma**(1/p),p)/schatten(X*gamma**(1/p),p)
            root=schatten(gamma[:,None]**(1/q)*E,q)**q
            bound=p*prob**(1/q)
            assert ratio<=p and root<=prob+1e-10 and target<=bound
            yield n,m,strict,p,err,ratio,prob,target,bound,root

def model(n,h):
    o,j,f=chain(n,2.5,h)
    return o,sum(j.values())+sum(f)

def marker(bits):
    w=tensor([np.array([1,1j*s])/np.sqrt(2.) for s in bits])
    return np.outer(w,w.conj())

def subspace():
    yield "m h beta columns smallest largest thermal projected dual gram pl_error".split()
    for m,h in product((2,3,4,5),(.73,1.51)):
        n=m+1
        ops,H=model(n,h)
        e,u=np.linalg.eigh(H)
        w=e[:,None]-e
        mask=(abs(w)>=.11)&(abs(w)<=15)
        # Compact uniform time density in this finite test.
        g=mask*(1-np.cos(.19*w))*np.sinc(.012*w/np.pi)
        xs=[]
        E=np.zeros_like(H)
        for sign in (-1,1):
            b=marker([sign]*m)
            E+=np.kron(b,I)
            for ext in (-1,1):
                c=np.array([1,ext])/np.sqrt(2.)
                xs.append((g*(dag(u)@np.kron(b,np.outer(c,c))@u)).ravel())
        A=np.stack(xs,axis=1)
        Q,s,_=np.linalg.svd(A,full_matrices=False)
        assert min(s)>1e-10
        E=dag(u)@E@u
        for beta in (.03,.9,2.4):
            root=dag(u)@gibbs(H,beta)@u
            p=np.trace(root@root@E).real
            Yx=dag(u)@ops[0][1]@u
            X=np.exp(1j*.47*w)*(Yx@root)
            lhs=norm(dag(Q)@X.ravel())
            rhs=norm((g*X)@E)/min(s)
            assert lhs<=rhs+1e-9 and norm(X@E)<=np.sqrt(p)+1e-9
            # Fourier transform on an exact discrete carrier circle.
            t=np.arange(9)-4
            a=np.exp(1j*t[:,None,None]*w*.26)*Yx*np.exp(-.2*t*t)[:,None,None]
            pack=np.fft.fft(a,axis=0,norm="ortho")
            B=np.vstack(pack)
            c=sum(np.exp(-.4*t*t))
            gram=norm(dag(B)@B-c*np.eye(2**n))
            er=abs(mass((B@root)@E)-p*c)
            near(er); near(gram)
            yield m,h,beta,len(xs),min(s),max(s),p,lhs,rhs,gram,er

def switch_data(m,M,h):
    n=(m+1)*M+1
    o,H=model(n,h)
    _,H0=model(m,h)
    y=tensor([np.array([1,1j])/np.sqrt(2.)]*m)
    p=np.sqrt(2)*(np.exp(.31j)*y).real
    v=H0@p-np.vdot(p,H0@p)*p
    width=norm(v)
    assert width>.05
    v/=width
    def block(d,j):
        return np.kron(np.kron(np.eye(2**((m+1)*j)),d),np.eye(2**(n-m-(m+1)*j)))
    marks=[block(np.outer(p,p),j) for j in range(M)]
    tags=[o[(m+1)*j+m][1] for j in range(M)]+[o[-1][1]]
    A=np.eye(2**n)
    branches=[]
    for j,P in enumerate(marks):
        branches.append(A@P@tags[j])
        A=A@(np.eye(2**n)-P)
    return H,p,v,width,branches+[A@tags[-1]]

def switch():
    yield "m count h beta signs involution marginal energy motion sign_error local_speed".split()
    for m,M in [(1,2),(1,3),(2,2)]:
        for h in (1.23,4.1):
            H,p,v,sigma,b=switch_data(m,M,h)
            e,u=np.linalg.eigh(H)
            rot=(u*np.exp(.08j*e))@dag(u)
            for beta in (.011,.17):
                O=gibbs(H,beta)
                def energy(A):
                    return mass((H@A-A@H)@O)
                rows=[]
                for i,sign in enumerate(product([-1,1],repeat=M+1)):
                    B=sum(s*A for s,A in zip(sign,b))
                    X=B@O
                    uerr=norm(B@B-np.eye(len(B)))+norm(B-dag(B))
                    gerr=norm(dag(X)@X-O@O)
                    near(uerr+gerr+abs(np.trace(B))+norm(B.real))
                    motion=norm(rot@X@dag(rot)-X)
                    assert motion<=.08*np.sqrt(energy(B))+1e-9
                    rows.append([m,M,h,beta,i,uerr,gerr,energy(B),motion])
                err=abs(np.mean([x[-2] for x in rows])-sum(map(energy,b)))
                near(err)
                tag=np.kron(np.eye(len(H)//2),Y)
                loc=norm(H@tag-tag@H,2)
                for r in rows:
                    yield *r,err,loc

def conditional():
    yield "m count h beta k mass sigma response gain dual direct_error norm_error cross_error".split()
    for m,M in [(1,2),(1,3),(2,2)]:
        for h in (2.41,6.53):
            H,p,v,sigma,branches=switch_data(m,M,h)
            unit=np.eye(len(H))
            signs=[(-1)**j for j in range(M+1)]
            B=sum(s*A for s,A in zip(signs,branches))
            inputs=[np.kron(np.outer(v,v),(I-signs[j]*Y)/2) for j in range(M)]
            tag=(I+signs[-1]*Y)/2
            for beta in (.009,.061,.14):
                O=gibbs(H,beta)
                gamma=O@O
                inverse=np.linalg.inv(O)
                for k in range(1,M+1):
                    b=0
                    direct=0j
                    gs=[]
                    for S in combinations(range(M),k):
                        D=tensor([inputs[j] if j in S else np.eye(2**(m+1)) for j in range(M)]+[tag])
                        L=sum(tensor([(np.kron(np.outer(p,v),(I-signs[j]*Y)/2) if j==l else
                                      inputs[j] if j in S else np.eye(2**(m+1))) for j in range(M)]
                                     +[tag]) for l in S)/np.sqrt(k)
                        near(norm(dag(L)@L-D))
                        b+=np.trace(gamma@D).real
                        direct+=np.trace(gamma@dag(L)@(H@B-B@H)@D)
                        Z=D@gamma@dag(L)
                        gs.append(H@Z-Z@H)
                    gain=direct.real/(b*sigma*np.sqrt(k))
                    if k==M:
                        # No unselected hits. These tiny examples have no dilute limit.
                        assert gain>1
                    G=sum(gs)
                    dual=norm(inverse@G)
                    err=abs(direct+np.trace(B@G))
                    nerr=abs(direct+np.trace((B@O)@(inverse@G)))
                    cross=abs(dual**2-sum(np.trace(dag(C)@inverse@inverse@D) for C in gs for D in gs))
                    near(err+nerr+cross,tol=2e-8)
                    assert abs(direct)<=min(b*norm(H@B-B@H,2),dual*norm(B@O))+2e-9
                    yield m,M,h,beta,k,b,sigma,direct.real,gain,dual,err,nerr,cross


def moments():
    # Two exact targets in the proof. Here solve the finite system in floating point.
    yield "n h beta nY amplitude diagonal1 diagonal2 diagonal3 upper det odd_error even_error sixth residual flip reality perturbation".split()
    n=7
    for h in (.57,1.39):
        o,H=model(n,h)
        Yc=o[0][1]
        T=[]
        for j in (1,2,3):
            t=o[0][0]@o[1][1]
            for l in range(2,2*j):
                t=t@o[l][2]
            T.append(t)
        def comm(A):
            return H@A-A@H
        u=Yc.copy()
        tri=[]
        for _ in T:
            u=comm(comm(u))
            tri.append([2*np.vdot(t,u).real/len(H) for t in T])
        diag=np.diag(tri)
        upper=norm(np.triu(tri,1))
        assert max(diag)<0 and upper<1e-9
        e,U=np.linalg.eigh(H)
        w=e[:,None]-e
        flip=tensor([np.array([[0.,1.],[1.,0.]])]*n)
        # An odd Hermitian dilation term disjoint from all low derivative words.
        eye=np.eye(len(H))
        G=[t@Yc for t in T[:2]]
        def rotate(A,x):
            for u,J in zip(x,G):
                R=np.cos(u/2)*eye+np.sin(u/2)*J
                A=R@A@dag(R)
            return A
        for beta in (.017,.046,.09):
            g=np.exp(-beta*e)
            g/=g.sum()
            def law(A):
                return abs(dag(U)@A@U)**2*g
            init=law(Yc)
            near((w*init).sum(),(w*np.tanh(.5*beta*w)*init).sum())
            weights=np.array([w**2,12/beta**2*(w**2-2/beta*w*np.tanh(beta*w/2))])
            for nY,amp in product([1,5],[.0004,.001,.003]):
                V=tensor([np.array([[0.,1.],[1.,0.]])]*(7-nY)+[Y]*nY)
                B=np.sqrt(1-amp**2)*Yc+amp*V
                near(norm(B@B-eye))
                def error(x):
                    return (weights*(law(rotate(B,x))-init)).sum(axis=(1,2))
                x=np.zeros(2)
                for i in range(8):
                    y=error(x)
                    dt=2e-6
                    jac=np.stack([(error(x+d)-error(x-d))/(2*dt) for d in dt*np.eye(2)],axis=1)
                    x-=np.linalg.solve(jac,y)
                    if norm(y)<1e-12:
                        break
                A=rotate(B,x)
                vals=law(A)-init
                gap=[(w**j*vals).sum() for j in (1,2,6)]
                re=norm(error(x))
                sym=norm(flip@A@flip+A)
                real=norm(A.real)
                assert max(abs(gap[0]),abs(gap[1]),re,sym,real)<1e-8
                near(norm(A@A-eye))
                yield n,h,beta,nY,amp,*diag,upper,np.linalg.det(jac),*gap,re,sym,real,norm(x)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--tables",nargs="+")
    args=parser.parse_args()
    for source in (gaps,products,triangles,subspace,switch,conditional,moments):
        if not args.tables or source.__name__ in args.tables:
            store(source.__name__,source(),args.save)
