"""Tests for simultaneous thermal currents. No remote data or external solver."""
from pathlib import Path
import sys, argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,projection,chain,gibbs

pi=np.pi
def trnorm(m):
    return np.linalg.svd(m,compute_uv=False).sum()

def posroot(M):
    a,U=np.linalg.eigh((M+M.T)/2)
    assert a[0]>-2e-10
    return (U*np.sqrt(np.maximum(a,0)))@U.T

def make(n,h,beta):
    ops,zz,fields=chain(n,2.5,h)
    H=(sum(zz.values())+sum(fields)).real
    e,U=np.linalg.eigh(H)
    d=len(e)
    omega=gibbs(H,beta).real
    Y=(1j*ops[0][1]).real
    vec=(U.T@(Y@omega)@U).ravel()
    gap=(e[:,None]-e).ravel()
    B=np.kron(U,U)
    cuts=[]
    errors=[]
    for i in range(1,n):
        cols,err,_,_=projection(n,zz,fields,range(i),beta,steps=48)
        assert norm(cols.imag)<1e-11
        v=B.T@cols.real
        Q=np.eye(d*d)-v@v.T
        errors.append(max(err,norm(Q@((U.T@omega@U).ravel())),norm(Q@Q-Q)))
        cuts.append(Q)
    return vec,gap,cuts,max(errors)

def simplex(v):
    w=np.sort(v)[::-1]
    z=(np.cumsum(w)-1)/(1+np.arange(len(w)))
    return np.maximum(v-z[np.flatnonzero(w>z)[-1]],0.)

def gauges(gap,beta):
    d=int(np.sqrt(len(gap)))
    scale=np.exp(-beta*.5*gap)
    for j in range(d):
        for l in range(j):
            E=np.zeros((d,d))
            E[j,l],E[l,j]=1.,-1.
            yield np.kron(np.eye(d),E.T)
            yield scale[:,None]*np.kron(E,np.eye(d))*scale

def solve():
    yield "instance sites field beta b step raw_equal raw_trial residual best lower smooth theta_max".split()
    case=0
    for n in (2,3):
        for h in (.17,.55,1.2):
            for beta in (.2,.8):
                v,gap,Q,err=make(n,h,beta)
                assert err<2e-8
                D=gap[None,:]-gap[:,None]
                for b in (.3,1.):
                    case+=1
                    rho=np.outer(v,v)*2*b/(2*b+1j*D)
                    S=posroot(rho.real)
                    G=np.stack(list(gauges(gap,beta)))
                    assert abs(1j*np.einsum("aij,ji->a",G,rho)).max()<1e-9
                    K=np.stack([n*q*D*np.sinc(D*t/pi) for q in Q for t in (0.,.2,.7,1.35)])
                    g=(S@G@S).reshape(len(G),-1)
                    _,s,basis=np.linalg.svd(g,full_matrices=False)
                    basis=basis[s>1e-10]
                    A=(S@K@S).reshape(len(K),-1)
                    H=A-(A@basis.T)@basis
                    lo=(1j*np.einsum("aij,ji->a",K,rho)).real
                    dim=len(v)
                    x=np.ones(len(K))/len(K)
                    raw=trnorm((x@A).reshape(dim,dim))
                    # Orthogonal gauge fit followed by simplex descent for a smooth norm.
                    eps=.002
                    def calc(y):
                        M=(y@H).reshape(dim,dim)
                        eig,U=np.linalg.eigh(1j*(M-M.T)/2)
                        f=np.sqrt(eig**2+eps**2)
                        grad=H@((U*(eig/f))@dag(U)).imag.ravel()
                        return f.sum(),abs(eig).sum(),grad
                    best=np.inf
                    rate=.5
                    for k in range(100):
                        old,_,grad=calc(x)
                        for trial in range(32):
                            y=simplex(x-rate*grad)
                            new,val,_=calc(y)
                            if new<=old+grad@(y-x)*.05+1e-13:
                                break
                            rate*=.5
                        assert new<=old+2e-12
                        x=y
                        rate=min(.8,rate*1.08)
                        best=min(best,val)
                        assert abs(x@lo)<=val+1e-7 and abs(x.sum()-1)<1e-10
                        yield case,n,h,beta,b,k+1,raw,trnorm((x@A).reshape(dim,dim)),val,best,x@lo,new,x.max()

def physical():
    yield "sites field beta b cut ode_error signed derived residual gauge_free".split()
    for n in (2,3,4):
        for h in (0.,.65):
            for beta in (.35,.85):
                v,gap,Q,err=make(n,h,beta)
                D=gap[None,:]-gap[:,None]
                for b in (.5,1.5):
                    rho=np.outer(v,v)*2*b/(2*b+1j*D)
                    S=posroot(rho.real)
                    for i,q in enumerate(Q):
                        signed=(1j*n*np.sum(q*D*rho.T)).real
                        derivative=2*b*n*(np.sum(q*rho.real)-v@q@v)
                        upper=n*trnorm(S@(q*D)@S)
                        assert abs(signed-derivative)<1e-9 and abs(signed)<=upper+1e-9
                        yield n,h,beta,b,i+1,err,signed,derivative,abs(signed-derivative),upper

def boxes():
    yield "seed tau b carrier_count diagonal_error offgrid lattice_error pair_error".split()
    rng=np.random.default_rng(72501)
    z,w=np.polynomial.legendre.leggauss(100)
    for k in range(100):
        tau=rng.uniform(2,30)
        b=rng.uniform(.1,2)/tau
        a=tau/8
        m=int(rng.integers(3,12))
        gaps=(np.arange(m)[None,:]-np.arange(m)[:,None])*pi/a
        rnd=rng.normal(size=(m,3))+1j*rng.normal(size=(m,3))
        M=dag(rnd.T)@rnd.T
        def lap(f,t):
            r=2*b+1j*f
            def box(c):
                return (np.exp((c+r[...,None])*a*z)@w)/(np.exp(c*a*z)@w)
            return r*box(2*b)*box(-2*b)*np.cosh(r*t)
        def response(f,t):
            return lap(f,t)/np.cosh(2*b*t)*2*b/lap(np.array(0.),0.)
        t=tau*rng.uniform(0,.25)
        R=3*response(gaps,t)-2*response(gaps,t/3)
        diag=max(abs(np.diag(R)-2*b))
        off=norm(R-np.diag(np.diag(R)))
        pair=norm(R*M-2*b*np.diag(np.diag(M)))
        near=abs(response(np.array(pi/(2*a)),t))
        assert max(diag,off,pair)<2e-9
        yield k,tau,b,m,diag,near,off,pair

def straight():
    yield "seed n commutator far_defect weighted_error shell_scaled phase_ratio".split()
    rng=np.random.default_rng(72502)
    for k in range(100):
        n=int(rng.integers(6,30))
        I=np.eye(n+1)
        Q=[]
        for j in range(n):
            p=I[:,:j+1].copy()
            u=rng.uniform(-.7,.7)
            p[:,j]=np.cos(u)*I[:,j]+np.sin(u)*I[:,j+1]
            Q.append(I-p@p.T)
        A=sum(Q)
        d,U=np.linalg.eigh(A)
        q=[U.T@f@U for f in Q]
        far=max(norm(q[i]@(I-q[i-2]),2) for i in range(2,n))
        comm=max(norm(q[i]@q[i+1]-q[i+1]@q[i],2) for i in range(n-1))
        B=[m-np.diag(d>=j+1) for j,m in enumerate(q)]
        coef=rng.uniform(-1,1,n)
        err=norm(sum(x*m for x,m in zip(coef,B)),2)
        shells=[]
        for j,M in enumerate(q):
            for r in (1,2,4):
                shells.append(r**1.5*max(norm((I-M)*(d>=j+1+r),2),norm(M*(d<=j+1-r),2)))
        t=10**rng.uniform(-2,-.1)
        val=I+(1-np.exp(-1j*t))*sum(np.exp(1j*t*(j+1))*m for j,m in enumerate(q))
        ratio=norm(val-np.diag(np.exp(1j*t*d)),2)/t**1.5
        assert far<1e-10 and err<4 and max(shells)<6 and ratio<4
        yield k,n,comm,far,err,max(shells),ratio

def polynomial():
    yield "seed b btau degree relative_error relative_majorant".split()
    rng=np.random.default_rng(72503)
    for k in range(100):
        b=10**rng.uniform(-4,.2)
        tau=rng.uniform(.1,2)/b
        degree=int(rng.integers(4,19))
        u=rng.uniform(-8,8)*b
        grid=np.linspace(-.5,.5,61)*b
        t=tau*np.linspace(-.5,.5,21)
        p=rng.random(len(t))
        p=(p+p[::-1])
        p/=np.exp(b*t)@p
        # Independent Taylor coefficients by a circular Cauchy integral.
        def f(z):
            return (np.exp(1j*(z[:,None]-u)*t)@p)/(b-1j*(z-u))
        arg=np.exp(2j*pi*np.arange(200)/200)
        c=np.fft.fft(f(arg*.75*b))/200
        y=np.polynomial.polynomial.polyval(grid/(.75*b),c[:degree+1])
        err=max(abs(y-f(grid))*abs(b-1j*(grid-u)))
        bound=48*(2/3)**(degree+1)
        assert err<=bound
        yield k,b,b*tau,degree,err,bound

def rank():
    yield "seed size kept gram_max thermal_max common_min paired_ratio".split()
    rng=np.random.default_rng(72504)
    for k in range(100):
        m=int(rng.integers(4,21))
        W=np.diag(.15+.3*rng.random(m))
        W+=np.outer(rng.normal(size=m),rng.normal(size=m))*(.6/np.sqrt(m))
        W*=np.sqrt(m)/norm(W)
        W=np.vstack((W,1j*W))/np.sqrt(2)
        gram=dag(W)@W
        D=rng.normal(size=(m,2))
        D=D@D.T*m/(norm(D)**2*16)
        a,U=np.linalg.eigh(gram)
        d,V=np.linalg.eigh(D)
        stack=np.vstack((dag(U[:,a>4]),dag(V[:,d>.25])))
        Z=dag(np.linalg.svd(stack,full_matrices=True)[2])[:,len(stack):]
        assert Z.shape[1]>=m/2
        gs=dag(Z)@gram@Z
        ts=dag(Z)@D@Z
        minimum=1e6
        for l in range(4):
            F=rng.normal(size=(m,m))
            T=np.eye(m)*.5+(F@F.T)/m
            mat=dag(Z)@(T-D)@Z
            minimum=min(minimum,np.linalg.eigvalsh(mat-gs/16)[0])
        G=rng.normal(size=(m,m))
        G=1j*(G-G.T)
        count=(np.linalg.eigvalsh(G)>=1).sum()
        ratio=2*count/norm(G)**2
        assert minimum>-1e-9 and ratio<=1+1e-10
        yield k,m,Z.shape[1],np.linalg.eigvalsh(gs)[-1],np.linalg.eigvalsh(ts)[-1],minimum,ratio

def masses():
    yield "seed bins radius count input_top smoothed_top divided".split()
    rng=np.random.default_rng(72505)
    for k in range(100):
        m=int(rng.integers(8,60))
        x=np.arange(m)+rng.random(m)
        w=rng.random(m)**4
        w/=w.sum()
        sm=(np.arctan((1+np.arange(m))[:,None]-x)-np.arctan(np.arange(m)[:,None]-x))/pi
        a=sm@w
        r=int(rng.integers(1,m//2))
        c=int(rng.integers(1,5))
        old=sum(sorted(w)[-r:])
        new=sum(sorted(a)[-c*r:])
        assert new<4*c*old
        yield k,m,c,r,old,new,new/(c*old)

def clock():
    yield "distance cutoff speed early outside_late leakage_late unit_kernel".split()
    for n in (128,256,512,1024,2048,4096):
        P=32*n
        k=2*pi*np.fft.fftfreq(P)
        x=abs(np.arange(-P//2,P//2))
        for R in (3,7,15,31):
            E=np.zeros(P)
            u=0.
            for r in range(1,R+1,2):
                term=np.sin(pi*r/2)/(r*r*np.log(np.e+r))
                E+=term*np.cos(k*r)
                u+=abs(term)*r
            a=np.abs((abs(k)-pi/2)*n**(1/3))
            f=np.exp(-1/np.maximum(1-a*a,1e-7))
            f/=norm(f)
            def outside(t,r):
                wave=np.fft.fftshift(np.fft.ifft(f*np.exp(1j*t*E),norm="ortho"))
                return norm(wave[x>=r])**2
            early=outside(.4*n/u,n+1)
            late=outside(2.8*n/u,2*n)
            kernel=abs(np.fft.fftshift(np.fft.ifft(np.exp(1j*E))))
            assert early<.2 and late>.75
            yield n,R,u,early,late,1-late,max(kernel*(1+x)**2)

def shadow():
    yield "seed bin_width subspace dimension rotation_error generator_error trajectory_error time_bound".split()
    rng=np.random.default_rng(72506)
    for k in range(100):
        n=int(rng.integers(9,60))
        m=int(rng.integers(3,n-1))
        d=rng.uniform(.0001,.02)
        x=rng.normal(size=n)
        x/=norm(x)
        y=rng.normal(size=m)
        y*=rng.uniform(.2,.9)/norm(y)
        c=np.r_[y,np.sqrt(1-y@y),np.zeros(n-m-1)]
        h=c-x
        V=np.eye(n)-2*np.outer(h,h)/(h@h)
        assert norm(V.T@x-c)<1e-12
        e=rng.random(n)*d
        alt=rng.random(n)*d
        err=norm(np.diag(e)-(V*alt)@V.T,2)
        t=rng.uniform(1,24)
        dyn=norm(x*np.exp(1j*t*e)-V@(c*np.exp(1j*t*alt)))
        assert err<=d and dyn<=t*err+1e-10
        yield k,d,m,n,norm(V.T@x-c),err,dyn,t*err

def signs():
    yield "b physical absolute trace_distance".split()
    for k in range(24):
        b=2.**(-k/2)
        v=np.array([1.,-np.exp(-.5)])
        v/=norm(v)
        omega=np.array([-1.,1.])
        rho=np.outer(v,v)*2*b/(2*b+1j*(omega-omega[:,None]))
        J=np.array([[0.,1.],[-1.,0.]])
        R=posroot(rho.real)
        bound=trnorm(R@J@R)
        signed=abs(1j*np.sum(J*rho.T))
        folded=signed/np.tanh(pi*b/2)
        assert signed<=folded<=bound+1e-10
        yield b,signed,folded,bound

def velocity():
    yield "seed size signed integral raw trace_bound covariance_error".split()
    rng=np.random.default_rng(72507)
    nodes,w=np.polynomial.legendre.leggauss(160)
    for k in range(100):
        n=int(rng.integers(3,20))
        v=rng.normal(size=n)
        v/=norm(v)
        gap=rng.uniform(-1,1,n)
        B=rng.normal(size=(n,n//2))
        q=np.linalg.qr(B)[0]
        Q=q@q.T
        b=rng.uniform(.7,1.2)
        D=gap[None,:]-gap[:,None]
        rho=np.outer(v,v)*2*b/(2*b+1j*D)
        s=rng.uniform(.05,1.9)
        K=Q*D*np.sinc(D*s/pi)
        j=(1j*np.sum(K*rho.T)).real
        z=(1+nodes)*s*.5
        f=(norm((np.exp(1j*np.outer(z,gap))*v)@q,axis=1)**2)
        a=2*b*s
        pred=(np.sinh(a)*np.sum(rho.real*Q)/s-b*(w@(np.cosh(a-2*b*z)*f)))
        S=posroot(rho.real)
        U=np.linalg.qr(B)[0]
        P=U@U.T
        M=S@K@S
        bound=np.sqrt(n//2)*norm(P@M@P)+2*norm(S-P@S)*norm(K@S)
        assert abs(pred-j)<1e-10 and abs(j)<=trnorm(M)+1e-9 and trnorm(M)<=bound+1e-10
        yield k,n,j,pred,trnorm(M),bound,norm(S@S-rho.real)

def measure():
    yield "seed tau b source_error conjugate_error density_error".split()
    rng=np.random.default_rng(72508)
    nodes,w=np.polynomial.legendre.leggauss(50)
    for k in range(100):
        tau=rng.uniform(.5,4)
        b=rng.uniform(.2,1.8)/tau
        u=rng.uniform(-3,3)
        v=rng.normal(size=13)
        v/=norm(v)
        e=rng.uniform(-2,2,len(v))
        x=b+1j*(u-e)
        X=np.sqrt(b/pi)*v/x
        s=rng.uniform(-tau,tau)
        ts=s*(1+nodes)/2
        source=np.sqrt(b/pi)*v*(np.exp(-x[:,None]*ts)@w)*s/2
        err=norm(np.exp(1j*s*e)*X-np.exp((b+1j*u)*s)*(X-source))
        flip=norm(v*np.exp(-1j*e*s)-np.conj(v*np.exp(1j*e*s)))
        mass=abs(norm(X)**2-(b/pi)*(v**2@(1/(b*b+(u-e)**2))))
        assert max(err,flip,mass)<1e-10
        yield k,tau,b,err,flip,mass


def inverse():
    yield "case field beta b tau basis count inverse_largest solve_norm residual target relative gram_error multiplier_error atom_error original_price residual_price physical_change extended_dim unseen positive fit_error".split()
    case=0
    for h in (.08,.19,.42,.79,1.23):
        for beta in (.21,.43,.68,.92):
            v,e,QQ,err=make(3,h,beta)
            assert err<3e-8
            P,Q=QQ
            gap=e[None,:]-e[:,None]
            for b in (.22,.35,.5,.72,1.):
                case+=1
                z=2*b
                tau=1.3/b
                a=tau/8
                t=2*a
                # Tilt at z is the product of the two normalized box transforms.
                m=(a*z/np.sinh(a*z))**2*np.sinh(2*a*z)/(2*a*z)
                c=tau*tau*z*z/m
                alpha=c/(2*np.sinh(a*z)**2)
                weights=np.array([c+alpha,-alpha/2,-alpha/2])
                atom=abs(weights@np.exp(z*np.array([0.,t,-t])))
                mult=c+alpha*(1-np.cos(t*gap))
                assert mult.min()>=c-1e-12
                # Direct independent evaluation using the two box integrals.
                arg=a*(z+1j*gap)
                box=np.sinh(arg)/arg*(a*z/np.sinh(a*z))
                direct=tau*gap*abs(box)**2/m
                T=Q*gap/(tau*(z*z+gap*gap))
                Y=mult*T
                check=norm(Y-Q*direct)
                assert check<1e-10 and atom<1e-10
                R=posroot((np.outer(v,v)*z/(z+1j*gap)).real)
                L=T-P@T@P
                cost=trnorm(R@Y@R)
                rest=trnorm(R@(mult*L)@R)
                change=abs(np.sum(1j*mult*(L-T)*np.outer(v,v)*z/(z-1j*gap)))
                # Small bin-polynomial span, order one on three consecutive bins.
                bins=np.floor(e/b).astype(int)
                B=[]
                center=int(np.floor(abs(e[np.argmax(abs(v))])/b))
                for j in range(center-1,center+2):
                    y=v*(bins==j)
                    B.extend((y,(e/b-j-.5)*y))
                V,s,_=np.linalg.svd(np.array(B).T,full_matrices=False)
                V=V[:,s>1e-8]
                d=V.shape[1]
                assert d>=2
                X=[]
                for i in range(d):
                    for j in range(i):
                        A=np.outer(V[:,i],V[:,j])
                        X.append((A-A.T)/np.sqrt(2))
                X=np.array(X)
                target=np.einsum('kij,ij->k',X,Y)
                # Adjoint of compression after the three point map.
                A=P@(mult*X)@P
                A=A.reshape(len(A),-1)
                U,s,W=np.linalg.svd(A,full_matrices=False)
                limit=.2
                kept=s>=limit
                solution=-W[kept].T@((U[:,kept].T@target)/s[kept])
                residual=target+A@solution
                expected=U[:,~kept]@(U[:,~kept].T@target)
                S=solution.reshape(P.shape)
                direct_res=np.einsum('kij,ij->k',X,Y+mult*(P@S@P))
                delta=max(norm(residual-expected),norm(residual-direct_res),norm(P@S@P-S))
                assert delta<2e-9 and norm(solution)<=norm(target)/limit+1e-10
                assert rest>=0 and norm(target)>1e-10
                # Receiver inverse on the three real translates, not only V.
                basis=np.column_stack((V,np.cos(t*e)[:,None]*V,np.sin(t*e)[:,None]*V))
                C,sv,_=np.linalg.svd(basis,full_matrices=False)
                C=C[:,sv>1e-9]
                uu,ss,ww=np.linalg.svd(P@C,full_matrices=False)
                keep=ss>=.1
                inv=(C@ww.T[:,keep]/ss[keep])@uu[:,keep].T
                bright=C@ww.T[:,keep]
                E=bright@bright.T
                dark=C@ww.T[:,~keep]
                corr=inv.T@T@inv
                defect=norm(C.T@(corr-E@T@E)@C)
                assert defect<2e-8 and norm(P@corr@P-corr)<2e-8
                rr=V.T@(mult*(T-corr))@V
                positive=sum(np.linalg.eigvalsh(1j*(rr-rr.T)/2)>1e-7)
                assert positive<=3*dark.shape[1]
                yield (case,h,beta,b,tau,d,sum(kept),1/s[0],norm(solution),norm(residual),
                       norm(target),norm(residual)/norm(target),delta,check,atom,cost,rest,change,C.shape[1],dark.shape[1],positive,defect)


def stress():
    # Compare the narrow test with the full occupied spectrum on the same inputs.
    yield "case field beta b gaps pairs retained weak minimum_gain target relative_020 relative_100 relative_200 actual_early visible predicted_pairs".split()
    case=0
    for h in (.08,.19,.42,.79,1.23):
        for beta in (.21,.43,.68,.92):
            v,e,(P,Q),err=make(3,h,beta)
            # Combine exact degeneracies at a stated numerical tolerance.
            B=[]
            lam=[]
            for j in np.unique(np.round(e,9)):
                y=v*(np.round(e,9)==j)
                if norm(y)>1e-9:
                    B.append(y/norm(y))
                    lam.append(j)
            U=np.array(B).T
            lam=np.array(lam)
            assert norm(v-U@(U.T@v))<1e-7
            pc=U.T@P@U
            qc=U.T@Q@U
            i,j=np.triu_indices(len(lam),1)
            x=lam[j]-lam[i]
            def outer(r,s):
                return pc[r[:,None],s[None,:]]
            gram=outer(i,i)*outer(j,j)-outer(i,j)*outer(j,i)
            for b in (.22,.35,.5,.72,1.):
                case+=1
                z=2*b
                tau=1.3/b
                a=tau/8
                m=(a*z/np.sinh(a*z))**2*np.sinh(2*a*z)/(2*a*z)
                mult=tau**2*z**2/m*(1+(np.sin(a*x)/np.sinh(a*z))**2)
                K=mult[:,None]*gram*mult
                l,W=np.linalg.eigh(K)
                assert l[0]>-1e-8
                tar=np.sqrt(2)*qc[i,j]*x*mult/(tau*(z*z+x*x))
                assert norm(tar)>1e-9
                def rem(cut):
                    return norm(W[:,l<cut**2].T@tar)/norm(tar)
                early=max(norm(P@(v*np.exp(1j*e*t))) for t in np.linspace(0,tau,31))
                visible=sum(np.linalg.svd(P@U,compute_uv=False)>.01)
                predicted=visible*(visible-1)//2
                assert sum(l>=.04)==predicted
                yield (case,h,beta,b,len(lam),len(i),sum(l>=.04),sum(l<.04),
                       np.sqrt(max(l[0],0)),norm(tar),rem(.2),rem(1.),rem(2.),early,visible,predicted)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    for fun in [boxes,clock,inverse,masses,measure,physical,polynomial,rank,shadow,signs,straight,stress,velocity,solve]:
        store(fun.__name__,fun(),args.record)
