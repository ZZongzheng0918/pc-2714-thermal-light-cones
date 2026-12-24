"""Local reproduction for the common-window estimates. No online data."""
from pathlib import Path
import sys, argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,projection,chain,gibbs

sqrt,pi=np.sqrt,np.pi
def window(x,b):
    # Unit mass symmetric smooth density approximated by a finite quadrature.
    r=np.linspace(-.49,.49,25)
    a=np.exp(-1/(1-4*r*r))
    a=a/(a@np.cosh(.8*r))
    h=np.minimum(np.abs(x)/(6*b),1.)
    left=np.exp(-1/np.maximum(1-h,1e-8))
    right=np.exp(-1/np.maximum(h-.5,1e-8))
    phi=sum(c*np.cos(.8*t*x/b) for t,c in zip(r,a))
    return phi*left/(left+right)

def packet(x,b):
    return sqrt(b/pi)/(b-1j*x)

def blocks(n,h,beta,withcut=False):
    ops,zz,fields=chain(n,2.5,h)
    H=sum(zz.values())+sum(fields)
    l,U=np.linalg.eigh(H.real)
    Om=U.T@gibbs(H,beta).real@U
    Y=U.T@(1j*ops[0][1]).real@U
    w=np.diag(Om)
    src=Y*w
    gap=l[:,None]-l
    if not withcut:
        return gap,w,src
    rot=np.kron(U,U)
    A=np.zeros((rot.shape[0],rot.shape[0]))
    err=0
    for i in range(1,n):
        cut,e,_,_=projection(n,zz,fields,range(i),beta,steps=44)
        Q=rot.T@cut.real
        A+=np.eye(len(A))-Q@Q.T
        err=max(err,e)
    return gap.ravel(),src.ravel(),A,err,w

def physical():
    yield 'length field beta b u transport source shift skew energy odd_relation'.split()
    for n in (2,3,4):
      for h in (.24,1.17):
       for beta in (.28,1.05):
        L,Y,A,err,_=blocks(n,h,beta,True)
        K=A*(L[None,:]-L[:,None])
        for b in (.16,.53):
         for u in (-1.42,.84):
            x=L-u
            X=packet(x,b)*Y
            src=norm((x+1j*b)*X-1j*sqrt(b/pi)*Y)
            f=window(x,b)
            Z=f*X
            R,Q=Z.real,Z.imag
            J=np.vdot(Z,1j*K@Z)
            e1=abs(J+2*R@K@Q)
            e2=abs(J-2*b*np.vdot(Z,A@Z)+2*sqrt(b/pi)*R@A@(f*Y))
            e3=0.
            r,t=np.polynomial.legendre.leggauss(36)
            for s in [-.81,.43]:
                early=s*sqrt(b/pi)/2*((t*np.exp(-b*s*(1+r)/2))@np.exp(.5j*s*(1+r[:,None])*x))*Y
                e3=max(e3,norm(np.exp(1j*s*x)*X-np.exp(b*s)*(X-early)))
            e4=norm(Q-x*R/b)
            assert max(e1,e2,e3,e4,src)<3e-11
            yield n,h,beta,b,u,err,src,e3,e1,e2,e4

def average():
    yield 'length field b u real_part adjoint exact_source omission'.split()
    for n in (2,3):
     for h in (.33,.91,1.68):
        L,Y,A,_,_=blocks(n,h,.73,True)
        for b in (.13,.31):
         t=np.linspace(-.43,.43,13)/b
         g=np.exp(-1/(1-(t*b/.5)**2))
         g/=sum(g)
         hs=np.r_[g,-g]
         s=np.r_[t+.5,t-.5]
         U=np.exp(1j*s[:,None]*L)
         D=A*(dag(U)@(hs[:,None]*U))
         for u in (-1.37,.02,1.64):
            X=packet(L-u,b)*Y
            d=2*np.sinh(b)*sum(g*np.exp(2*b*t))
            dif=np.vdot(X,D@X)-d*np.vdot(X,A@X)
            exact=0j
            for j,z in enumerate(s):
                early=(1-np.exp((-b+1j*(L-u))*z))*X
                exact+=hs[j]*np.exp(2*b*z)*(np.vdot(early,A@early)-2*np.vdot(X,A@early).real)
            a=abs(dif-exact)
            e=norm(D.real)
            skew=norm(D-dag(D))
            assert max(e,a,skew)<2e-11
            yield n,h,b,u,e,skew,a,abs(dif)

def translation():
    yield 'length field beta b shift right left wrong_left tilted'.split()
    for n in (2,3):
     for h in (.21,1.05):
      for beta in (.3,.92):
        L,w,Y=blocks(n,h,beta)
        t=L.ravel()
        tilt=w[:,None]/w
        e=norm(tilt-np.exp(-beta*L/2))
        for b in (.31,.62):
          du=b/48
          u=np.arange(t.min()-10*b,t.max()+10*b,du)
          def filt(x):
              return window(x,b)*packet(x,b)
          X=filt(L-u[:,None,None])*Y
          for d in (0.,.47*b,1.6*b):
            Z=filt(L-u[:,None,None]-d)*Y
            a=np.arange(-10*b,10*b,du)
            m=np.vdot(filt(a),filt(a-d))*du
            cost=np.diag(w*w)*m
            r=norm(np.einsum('uij,uik->jk',X.conj(),Z)*du-cost)
            l=norm(np.einsum('uij,ukj->ik',Z*tilt,(X*tilt).conj())*du-cost)
            wrong=norm(np.einsum('uij,ukj->ik',Z,X.conj())*du-cost)
            assert max(l,r,e)<2e-8
            yield n,h,beta,b,d,r,l,wrong,e

def stress(i):
    rng=np.random.default_rng(200093+i)
    n=20+int(rng.integers(25))
    b=10**rng.uniform(-2,-.15)
    case=i%5
    t=b*rng.uniform(-12,12,n)
    if case==1: t=b*rng.integers(-6,7,n).astype(float)
    if case==2: t=b*rng.standard_normal(n)*1.e-4
    if case==3: t=b*(rng.choice([-3.,3.],n)+.03*rng.standard_normal(n))
    if case==4: t=b*np.linspace(-10,10,n)
    mu=rng.lognormal(0.,1.+case/2,n)
    mu/=mu.sum()
    return rng,b,t,mu

def scan(i):
    rng,b,t,mu=stress(i)
    n=len(t)
    u=b*(np.arange(-8,8)+.18)
    X=packet(t[:,None]-u,b)*sqrt(mu[:,None])
    X=X/norm(X,axis=0)
    even=norm(X.real,2)**2
    odd=norm(X.imag,2)**2
    assert even<=2+pi+1e-9
    # Covariance on [-3b,3b), including all compatible spectral bins.
    du=b/48
    u=b*((np.arange(288)+.5)/48-3)
    X=packet(t[:,None]-u,b)*sqrt(mu[:,None])
    p=norm(X,axis=0)**2
    Z=X*window(t[:,None]-u,b)
    a=np.sort(p.reshape(6,48).sum(axis=1)*du)[::-1]
    j=np.floor(t/b).astype(int)
    m=np.sort(np.array([sum(mu[j==l]) for l in range(-9,9)]))[::-1]
    C=(Z@dag(Z))*du
    val=np.linalg.eigvalsh(C)[::-1]
    cum=np.cumsum(val)
    k=min(len(val),len(m))
    ratio=max(cum[:k]/np.maximum(1e-15,np.cumsum(m[:k])))
    assert min(val)>-2e-12 and ratio<100 and sum(val)<=sum(m)+1e-7
    A=rng.standard_normal((n,n))
    K=(A-A.T)/np.sqrt(n)
    sign=np.einsum("ij,ij->j",Z.conj(),(1j*K)@Z).real
    cross=-2*np.einsum("ij,ij->j",Z.real,K@Z.imag)
    assert norm(sign-cross)<1e-9
    signed=np.sum(sign**2/p)*du
    bound=a@(np.linalg.svd(K,compute_uv=False)[:6]**2)
    assert signed<=8*(2+pi)*bound+1e-10
    # Optimize a fixed real receiving subspace against the signed covariance.
    S=rng.standard_normal((n,n))/sqrt(n)
    keep=np.where(sign>=0,1.,0.)
    F=((S@(Z*keep))@dag(Z))*du
    G=-(F.imag+F.imag.T)/2
    v,U=np.linalg.eigh(G)
    rank=1+i%5
    P=U[:,-rank:]@U[:,-rank:].T
    V=(P@S-S.T@P)/2
    jx=np.einsum("ij,ij->j",Z.conj(),(1j*V)@Z).real
    sub=abs(du*(jx@keep)-sum(v[-rank:]))
    assert sub<1e-10
    return [[i,i%5,n,b,even,odd],[i,n,ratio,cum[0],sum(val),sum(m)],
            [i,signed,bound,norm(sign-cross)],[i,rank,sum(v[-rank:]),sub]]

def witness():
    yield "length field b trace positive best share rhs left beta".split()
    for n in (2,3):
     for h in (.3,.94,1.72):
      for beta in (.38,.88):
        L,Y,A,_,w=blocks(n,h,beta,True)
        J=1j*A*(L[None,:]-L[:,None])
        for b in (.17,.51):
            u=(np.arange(192)-95.5)*b/32+.75
            du=b/32
            d=L[:,None]-u
            Z=(window(d,b)*packet(d,b))*Y[:,None]
            F=((np.sum(Z.conj()*(J@Z),axis=0)).real>1.e-11)
            cov=(Z[:,F]@dag(Z[:,F]))*du
            j=float(np.trace(J@cov).real)
            # Exact eigenvalues of the empirical covariance replace any universal constant.
            val=np.maximum(0.,np.linalg.eigvalsh(cov)[::-1])
            before=np.maximum(0.,np.linalg.eigvalsh(J)[::-1])@val
            e=np.linalg.eigh(J)[1][:,-1].reshape(len(w),len(w))
            mod=w[:,None]/w
            c=np.linalg.eigh(dag(e)@e)[1][:,-1]
            q=np.linalg.eigh((mod*e)@dag(mod*e))[1][:,-1]
            P=np.kron(np.eye(len(w)),np.outer(c,c.conj()).T)
            Lw=np.kron(np.outer(q,q.conj()),np.eye(len(w)))*np.outer(mod.ravel(),mod.ravel())
            best,r,l=before,0.,0.
            for alpha in (0.,.05,.25,1.):
             for delta in (0.,.05,.25,1.):
                price=alpha*sum(w*w*abs(c)**2)+delta*sum(w*w*abs(q)**2)
                H=J-alpha*P-delta*Lw
                bound=price+np.maximum(0.,np.linalg.eigvalsh(H)[::-1])@val
                assert j<=bound+1.e-8
                if bound<best:
                    best,r,l=bound,alpha,delta
            yield n,h,b,j,before,best,best/max(before,1.e-12),r,l,beta

def control():
    yield 'spins time field beta commutator source early late'.split()
    for n in (4,5,6,7):
      signs=1.-2*((np.arange(2**n)[:,None]>>np.arange(n))%2)
      x=np.arange(n)
      J=np.triu(np.maximum(1,np.abs(x[:,None]-x)).astype(float)**(-2.5),1)
      energy=((signs@J)*signs).sum(axis=1)
      L=energy[np.arange(len(energy))^1]-energy
      for beta in (.32,.95):
        src=np.exp(-.5*beta*(energy-energy.min()))*signs[:,0]
        src/=norm(src)
        for T in (3.,6.,10.,18.):
            def V(t): return np.exp(1j*t*L)*src
            t,dt=np.polynomial.legendre.leggauss(112)
            s=.6+.2*t
            psi=np.exp(-1/(1-t*t))
            dpsi=-10*t*psi/(1-t*t)**2
            W=src[:,None]*np.exp(1j*T*L[:,None]*s)
            P=2*(W*(psi*dt))@dag(W)
            A=P.real*.2*T
            A0=norm(A,2)
            A/=A0
            j=1j*(2*(W*(dpsi*dt))@dag(W)).imag*.2/A0
            com=norm(j-1j*A*(L[None,:]-L[:,None]))
            b=2/T
            z=packet(L-.74,b)*src
            err=abs(np.vdot(z,j@z)-2*b*np.vdot(z,A@z)+2*sqrt(b/pi)*np.vdot(z,A@src).real)
            assert com<5e-9 and err<5e-9
            def val(t): return np.vdot(V(t),A@V(t)).real
            yield n,T,0,beta,com,err,val(0),val(.6*T)

def pole():
    yield "size even_norm odd_norm concentration".split()
    for n in (2,4,8,16,32,64,128,256):
        X=packet(3+np.arange(n),1.)
        X/=abs(X)
        even,odd=norm(X.real)**2,norm(X.imag)**2
        assert even<1 and odd>n-1
        yield n,even,odd,odd/n


def isotonic(x):
    # Euclidean projection onto the nonnegative decreasing cone.
    blocks=[]
    for z in x:
        blocks.append([float(z),1])
        while len(blocks)>1 and blocks[-1][0]*blocks[-2][1]>blocks[-2][0]*blocks[-1][1]:
            a,c=blocks.pop()
            blocks[-1][0]+=a
            blocks[-1][1]+=c
    return np.array([max(0.,v/m) for v,m in blocks for _ in range(m)])

def opt():
    yield "case length field beta width step exact raw dual best feasible lower".split()
    case=0
    for n in (2,3):
     for h in (.3,.94,1.72):
      for beta in (.38,.88):
        L,Y,A,_,w=blocks(n,h,beta,True)
        d=len(w)
        m=(w[:,None]/w).ravel()
        gamma=np.diag(w*w)
        K=1j*A*(L[None,:]-L[:,None])
        for b in (.17,.51):
            case+=1
            u=(np.arange(192)-95.5)*b/32+.75
            du=b/32
            x=L[:,None]-u
            Z=window(x,b)*packet(x,b)*Y[:,None]
            keep=(np.sum(Z.conj()*(K@Z),axis=0)).real>1.e-11
            # Project to the real active spectral columns. Numerically combine equal gaps.
            keys=np.round(L,10)
            E=[]
            for key in np.unique(keys[abs(L-.75)<=9*b]):
                col=Y*(keys==key)
                if norm(col)>1.e-11:
                    E.append(col/norm(col))
            if len(E)==0 or not np.any(keep):
                assert norm(Z[:,keep])<1.e-8
                for it in range(1,101):
                    yield case,n,h,beta,b,it,0.,0.,0.,0.,0.,0.
                continue
            E=np.stack(E,axis=1)
            assert norm(Z-E@(E.T@Z))<1e-8
            Z=E.T@Z[:,keep]
            cov=du*(Z@dag(Z))
            val=np.maximum(0.,np.linalg.eigvalsh(cov)[::-1])
            H=E.T@K@E
            exact=np.trace(H@cov).real
            raw=np.maximum(0.,np.linalg.eigvalsh(H)[::-1])@val
            best,lower=raw,0.
            dr=np.zeros((d,d),complex)
            dl=dr.copy()
            def pos(v):
                a,U=np.linalg.eigh((v+dag(v))/2)
                return (U*np.maximum(0.,a))@dag(U)
            def adj(M):
                P=(E@M@E.T).reshape(d,d,d,d)
                return np.einsum('aiaj->ji',P),np.einsum('aibi->ab',P*(np.outer(m,m).reshape(P.shape)))
            def cost(R,Lt):
                P=np.kron(np.eye(d),R.T)+np.kron(Lt,np.eye(d))*np.outer(m,m)
                return E.T@P@E
            def scale(P):
                return np.linalg.eigvalsh(P/np.outer(w,w))[-1]
            assert max(map(scale,adj(cov)))<1+1e-7
            def evalcost(r,l):
                return (np.trace(gamma@(r+l))).real
            def evaluate(r,l,alpha):
                M=H-cost(r,l)
                e,V=np.linalg.eigh(M)
                e=e[::-1]
                V=V[:,::-1]
                off=isotonic(e-alpha*val)
                z=np.maximum(e-off,0)/alpha
                assert min(np.cumsum(val-z))>-1.e-8
                assert max(abs((np.cumsum(val-z))*(off-np.r_[off[1:],0])))<1.e-8
                assert np.all(np.diff(z)<1.e-8)
                Q=(V*z)@dag(V)
                G=evalcost(r,l)
                return G+np.maximum(e,0)@val,G+e@z-alpha*(z@z)/2,Q
            mean=np.zeros_like(H)
            step=max(1.e-6,norm(H))/max(.01,norm(val))
            for it in range(1,101):
                alpha=max(1.e-6,norm(H))*.08/max(.01,norm(val))
                _,f,Q=evaluate(dr,dl,alpha)
                a,c=adj(Q)
                assert abs(np.trace(cost(dr,dl)@Q)-np.trace(dr@a+dl@c))<1e-7
                mean+=(Q-mean)/it
                primal=np.trace(H@mean).real/max(1.,*map(scale,adj(mean)))
                lower=max(lower,primal)
                step*=1.25
                for _ in range(96):
                    r=pos(dr+step*(a-gamma))
                    l=pos(dl+step*(c-gamma))
                    valnow,new,_=evaluate(r,l,alpha)
                    sq=norm(r-dr)**2+norm(l-dl)**2
                    if new<=f-sq/(2*step)+1.e-13:
                        break
                    step*=.5
                else:
                    raise AssertionError("line search failed")
                dr,dl=r,l
                best=min(best,valnow)
                assert best+1e-7>=max(exact,lower)
                yield case,n,h,beta,b,it,exact,raw,valnow,best,primal,lower


def phase():
    yield "case length field beta b step true raw ordered trial best primal".split()
    case=0
    for n in (2,3):
     for h in (.30,.94,1.72):
      for beta in (.38,.88):
        L,Y,A,_,w=blocks(n,h,beta,True)
        d=len(w)
        m=(w[:,None]/w).ravel()
        K=A*(L[None,:]-L[:,None])
        def gauge(R,S):
            return np.kron(np.eye(d),R.T)+np.kron(S,np.eye(d))*np.outer(m,m)
        dirs=[]
        for i in range(d):
         for j in range(i):
            W=np.zeros((d,d))
            W[i,j]=1
            W-=W.T.copy()
            dirs.extend([gauge(W,0*W),gauge(0*W,W)])
        for b in (.17,.51):
            case+=1
            rho=np.outer(Y,Y)*(2*b)/(2*b-1j*(L[:,None]-L[None,:]))
            val,vec=np.linalg.eigh(rho.real)
            assert min(val)>-1e-10
            P=vec[:,val>1e-12]*np.sqrt(val[val>1e-12])
            def pull(D):
                c=P.T@D@P
                return (c-c.T)/2
            def trace(M):
                return np.linalg.svd(M,compute_uv=False).sum()
            H=pull(K)
            J=np.trace(1j*K@rho).real
            exact=2*b*(np.trace(A@rho).real-Y@A@Y)
            assert abs(J-exact)<1e-10
            for D in dirs:
                assert abs(np.trace(1j*D@rho))<1.e-9
            ordered=np.maximum(0.,np.linalg.eigvalsh(1j*K)[::-1])@np.linalg.eigvalsh(rho)[::-1]
            raw=best=trace(H)
            dim=H.shape[0]
            R=np.stack([pull(D).ravel() for D in dirs],axis=1)
            U,s,_=np.linalg.svd(R,full_matrices=False)
            basis=U[:,s>max(1.e-9,s[0]*1.e-9)]
            def project(G):
                M=(basis@(basis.T@G.ravel())).reshape(H.shape)
                return (M-M.T)/2
            # Douglas-Rachford splitting on the residual in an affine space of matrices.
            # Return feasible bounds, independent of convergence.
            x=H.copy()
            tau=max(norm(H,2)/3,1.e-7)
            lower=0.
            for step in range(1,101):
                y=H+project(x-H)
                now=trace(y)
                best=min(best,now)
                dual=(y-x)/tau
                dual-=project(dual)
                dual/=max(1.,norm(dual,2))
                lower=max(lower,np.sum(dual*H))
                assert best+2.e-7>=max(abs(J),lower)
                assert norm(project(dual))<1.e-6
                V,l,W=np.linalg.svd(2*y-x,full_matrices=False)
                x=x+(V*np.maximum(l-tau,0.))@W-y
                x=(x-x.T)/2
                yield case,n,h,beta,b,step,J,raw,ordered,now,best,lower

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    save=p.parse_args().record
    for f in (physical,average,translation,pole,witness,control,opt,phase):
        store(f.__name__,f(),save)
    rows=[scan(i) for i in range(100)]
    for j,(name,fields) in enumerate([
        ("bessel","trial type n b even odd"),
        ("covariance","trial n kyfan top trace mass"),
        ("signed","trial weighted ordered cross"),
        ("receiver","trial rank selected residual")]):
        store(name,iter([fields.split()]+[r[j] for r in rows]),save)

if __name__=="__main__":
    main()
