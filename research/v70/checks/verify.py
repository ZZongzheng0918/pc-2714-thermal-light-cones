"""Finite diagnostics for thermal histories. Requires NumPy and the standard library."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, norm, dag, mass, chain, projection, argparse, store
from itertools import product

def near(x,y=0,tol=3e-9):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def orbit(n,h,beta):
    ops,J,F=chain(n,2.5,h)
    H=sum(F)+sum(J.values())
    e,U=np.linalg.eigh(H)
    g=np.exp(-beta*(e-e[0]))
    g/=sum(g)
    w=e[:,None]-e
    X=dag(U)@ops[0][1]@U*np.sqrt(g)
    return w,X,U,J,F

def gram():
    yield "n h beta time gram_error projection_error tree_loss ridge_cost gram_max".split()
    for n,h,beta in product((4,5,6),(.75,1.45),(.09,.45)):
        w,X,U,J,F=orbit(n,h,beta)
        def vec(t):
            return (U@(X*np.exp(1j*t*w))@dag(U)).ravel()
        # Use the actual cut ODE. With three cuts, split at the middle first.
        q=[]
        err=[]
        for cut in (1,2,3):
            A,r,_,_=projection(n,J,F,range(cut),beta,steps=24)
            q.append(A)
            err.append(r)
        def obs(B):
            a=q[1]@(dag(q[1])@B)
            c=q[0]@(dag(q[0])@a)
            d=q[2]@(dag(q[2])@(B-a))
            return np.vstack([a-c,d,B-a-d]),c
        times=np.linspace(-.11,.11,7)
        S=np.stack([vec(t) for t in times],axis=1)
        G=dag(S)@S
        Y,Z=obs(S)
        shape=norm(G-dag(Y)@Y-dag(Z)@Z)
        spectral=(abs(X.ravel())**2*np.exp(1j*w.ravel()*times[0])).sum()
        ge=abs(G[3,0]-spectral)
        near(ge+shape)
        rho=norm(Y,2)**2+1e-9
        for t in (.05,.21,.7,1.6):
            v=vec(t)
            r=dag(S)@v
            ridge=2*(1-np.vdot(r,np.linalg.solve(G+rho*np.eye(len(times)),r)).real)
            lost=mass(obs(v[:,None])[0])
            assert lost<=ridge+1e-9
            yield n,h,beta,t,ge,max(err),lost,ridge,shape

def carrier():
    yield "n beta b u norm_error source_error shift_error phase_error mixed_error".split()
    for n,beta,b,u in product((3,4,5),(.07,.66),(.031,.5),(-1.6,.07,.8,2.1)):
        w,X,U,J,F=orbit(n,1.,beta)
        A,r,_,_=projection(n,J,F,range(1),beta)
        def Q(x):
            y=(U@x@dag(U)).ravel()
            return y-A@(dag(A)@y)
        def pair(x,y):
            return np.vdot(Q(x),Q(y))
        def data(s):
            R=np.sqrt(b/np.pi)*X/(b+1j*(s-w))
            Y=R*(1-np.exp(-b+1j*(w-s)))
            return R,Y
        R,Y=data(u)
        v=u+.19
        S,Z=data(v)
        den=(abs(X)**2*b/np.pi/(b*b+(u-w)**2)).sum()
        a=abs(mass(R)-den)
        c=norm((w-u+1j*b)*R-1j*np.sqrt(b/np.pi)*X)
        d=norm(np.exp(1j*w)*R-np.exp(b+1j*u)*(R-Y))
        ph=norm((w-u)*R)**2-b/np.pi
        left=pair(np.exp(1j*w)*R,np.exp(1j*w)*S)-pair(R,S)
        right=np.expm1(2*b+1j*(v-u))*pair(R,S)+np.exp(2*b+1j*(v-u))*(pair(Y,Z)-pair(Y,S)-pair(R,Z))
        gap=abs(left-right)
        near(a+c+d+gap)
        assert ph<=2e-10
        yield n,beta,b,u,a,c,d,ph,gap

def poisson():
    yield "lines a center ratio log_integral budget gap norm_ratio".split()
    # Angular integration of the boundary logarithm on the Cauchy measure.
    rng=np.random.default_rng(702)
    ang=(np.arange(32768)+.5)*np.pi/32768-np.pi/2
    for m in (3,7,13):
        w=rng.normal(size=m)
        mu=rng.uniform(.2,2,size=m)
        mu/=sum(mu)
        z=rng.normal(size=m)+1j*rng.normal(size=m)
        z/=norm(z)
        for a,u in product((.07,.35,.8),(-.5,0,.7,1.6)):
            def X(b,t):
                return np.sqrt(b*mu/np.pi)/(b+1j*(np.asarray(t)[...,None]-w))
            V=X(2*a,u)
            ratio=abs(np.vdot(z,V))**2/mass(V)
            arr=X(a,u+a*np.tan(ang))
            p=(abs(arr)**2).sum(axis=1)
            g=abs(arr@z.conj())**2
            val=np.log(p/g).mean()
            bound=np.log(2/ratio)
            assert val<=bound+1e-4
            err=p.mean()/mass(V)-1
            near(err,tol=1e-6)
            yield m,a,u,ratio,val,bound,bound-val,err

def poles():
    yield "degree count width near_error tail_error complex_error weight_peak signed_variance".split()
    rng=np.random.default_rng(703)
    x=np.linspace(-5.3,5.3,1537)
    for m,l,a in product((8,16,32,64),(1,2,3),(.01,.09,.3)):
        loc=rng.uniform(-2,2,l)+1j*a
        z=3.11+1j*a
        b=np.sinc(x/np.pi)**(2*m)
        q=np.prod((x[:,None]-loc)/8,axis=1)
        W=b*q
        nearterms=W*(1/(x[:,None]-loc)).sum(axis=1)
        poly=b*sum(np.prod((x[:,None]-np.delete(loc,j))/8,axis=1)/8 for j in range(l))
        k=m//2
        geom=-sum((x/z)**j for j in range(k))/z
        tail=W/(x-z)
        r=W*geom+tail*(x/z)**k
        c=(1/(x-z))*(-1j)
        er=norm(c-1/(a+1j*(x-z.real)))
        normw=max(abs(W)*np.maximum(1.,abs(x))**k)
        assert normw<1+1e-10
        near(norm(nearterms-poly)+norm(tail-r)+er)
        f=(W*(1+1j*x)).real
        var=np.mean(f**2)
        yield m,l,a,norm(nearterms-poly),norm(tail-r),er,normw,var

def packing():
    yield "points spacing b_over_spacing hilbert absolute factor_error ratio".split()
    rng=np.random.default_rng(704)
    for n,s in product((4,12,40,128,256),(1e-5,.001)):
        u=np.cumsum(rng.uniform(1,1.1,n)*s)
        A=rng.standard_normal((n,5))+1j*rng.standard_normal((n,5))
        A/=norm(A,axis=1,keepdims=True)
        B=np.roll(A,2,axis=0)
        F=A.conj()@B.T
        for rel in (.001,.5,1,13):
            b=rel*s
            H=1/np.expm1(2*b+1j*(u[None,:]-u[:,None]))
            np.fill_diagonal(H,0)
            ratio=norm(F*H,2)/norm(H,2)
            direct=sum(A[:,k,None].conj()*H*B[None,:,k] for k in range(A.shape[1]))
            fe=norm((direct-F*H)*s)
            near(fe)
            assert ratio<=1+1e-9 and s*norm(H,2)<8
            yield n,s,rel,s*norm(H,2),s*norm(abs(H),2),fe,ratio

def rigidity():
    yield "beta mix delay full_gram wrong_energy deficit deficit_error exact_mean stable_slack".split()
    # Physical Y swaps energies zero and two. A fake pair preserves the time Gram.
    E=np.arange(5.)
    diff=E[:,None]-E
    for beta,mix in product((.06,.35,1.,1.6),(0,.05,.5,.9,1)):
        g=np.exp(-beta*E)
        g/=sum(g)
        O=np.diag(np.sqrt(g))
        C0=np.diag([0.,1.,0.,1.,1.])
        Y=np.zeros((5,5))
        Y[2,0]=1.
        alpha=(np.exp(-beta)-np.exp(-2*beta))/(np.exp(-beta)-np.exp(-3*beta))
        C=np.sqrt(1-mix)*Y
        C[3,0]=np.sqrt(mix*alpha)
        C[2,1]=np.sqrt(mix*(1-alpha)*g[0]/g[1])
        A=[Y.T,C0,Y]
        B=[C.T,C0,C]
        lines=[-2,0,2]
        def storegram(M):
            return np.array([[np.vdot(x@O,y@O).real for x in M] for y in M])
        ge=norm(storegram(A)-storegram(B))
        overlap=lambda M:sum(np.trace(dag(x)@O@x@O).real for x in M)
        deficit=overlap(A)-overlap(B)
        err=abs(deficit-.5*sum(np.exp(.5*beta*l)*mass(O@x-np.exp(-.5*beta*l)*x@O) for l,x in zip(lines,B)))
        bad=sum(mass(((diff-l)*x)@O) for l,x in zip(lines,B))
        near(ge+err)
        if mix:
            assert deficit>0 and bad>0
        for t in (.2,1.,4.):
            mean=sum(mass(((np.exp(1j*t*diff)-np.exp(1j*l*t))*x)@O) for l,x in zip(lines,B))
            slack=128*(1+(t/beta)**2)*np.exp(beta)*deficit-mean
            assert slack>-1e-9
            yield beta,mix,t,ge,bad,deficit,err,mean,slack

def sector(n,beta):
    S=1-2*((np.arange(2**n)[:,None]>>np.arange(n-1,-1,-1))&1)
    E=sum((S[:,j]*S[:,i])/(j-i)**2.5 for j in range(n) for i in range(j))
    flip=np.arange(len(S))^(2**(n-1))
    p=np.exp(-beta*E)
    p/=p.sum()
    pi=np.sqrt(p*p[flip])
    delta=E[flip]-E
    X=1j*S[:,0]*np.sqrt(p)
    # Two-spin constant word, prefix in front of the final tag.
    event=S[:,-3]==S[:,-2]
    D=np.where(event,S[:,-2]*S[:,-1],1.)
    sign=S[:,-1]
    mean=np.repeat((pi*sign).reshape(-1,2).sum(axis=1)/pi.reshape(-1,2).sum(axis=1),2)
    D0=event*S[:,-2]*(sign-mean)
    return pi,delta,X,event,D,D0

def expectation(pi,x,k):
    w=np.sqrt(pi)
    v=(w*x).reshape(-1,2**k).sum(axis=1)/pi.reshape(-1,2**k).sum(axis=1)
    return w*np.repeat(v,2**k)

def diagonal():
    yield "sites beta t gram_error norm_error nesting cov_error single_hit changed_hit cross".split()
    for n,beta in product((5,7,9,12),(.08,.47,1.05)):
        pi,d,X,hit,D,D0=sector(n,beta)
        def P(x,k=1):
            return expectation(pi,x,k)
        for t in (.0,.35,1.,2.5):
            V=X*np.exp(1j*t*d)
            W=D*V
            G=abs(np.vdot(X,V)-np.vdot(D*X,W))
            ne=abs(mass(V)-mass(W))
            nesting=norm(P(P(W),2)-P(W,2))
            cov=norm(P(D0*np.sqrt(pi)))
            near(G+ne+nesting+cov)
            yield n,beta,t,G,ne,nesting,cov,mass((V-P(V))[hit]),mass((W-P(W))[hit]),abs(np.vdot(X,D0*V))

def frame():
    yield "sites beta T gram_error fixed skew_error early late_base late_new residual frame_norm".split()
    for n,beta,T in product((5,6,7,8),(.15,.43),(2.,5.,10.)):
        pi,d,X,hit,D,D0=sector(n,beta)
        def V(t):
            return X*np.exp(1j*t*d)
        s=np.linspace(-T,T,301)
        # Finite quadrature with a cosine taper between one third and five sixths.
        chi=np.where((abs(s)>T/3)&(abs(s)<5*T/6),np.sin(2*np.pi*(abs(s)/T-1/3))**2,0)
        Y=V(0)[:,None]*np.exp(1j*d[:,None]*s)
        P=(Y*(chi*(s[1]-s[0])))@dag(Y)
        K=(D0[:,None]-D0[None,:])*P
        Q=np.eye(len(X))-np.outer(X,X.conj())
        K=Q@K@Q
        skew=norm(K+dag(K))+norm(K.imag)
        eig,U=np.linalg.eigh(1j*K)
        W=(U*np.exp(-.06j*eig))@dag(U)
        fixed=norm(W@X-X)
        transformed=W@Y[:,::20]
        ge=norm(dag(transformed)@transformed-dag(Y[:,::20])@Y[:,::20])
        near(skew+fixed+ge)
        early=norm(W@V(.11*T)-V(.11*T))
        late=V(.61*T)
        def score(v):
            return mass((v-expectation(pi,v,1))[hit])
        residual=T*norm((d[:,None]-d[None,:])*W,2)
        yield n,beta,T,ge,fixed,skew,early,score(late),score(W@late),residual,norm(P,2)


def rankbudget():
    # Exact top-mass optimization on small lists, with parity-separated Bessel tests.
    rng=np.random.default_rng(705)
    yield "bins outputs selected norm_even norm_odd participation total_projection upper".split()
    for n,d in product((13,31,65),(5,11,18)):
        data=rng.normal(size=(d,n))+1j*rng.normal(size=(d,n))
        for p in (0,1):
            block=data[:,p::2]
            block/=norm(block,2)
        a,b=[norm(data[:,p::2],2)**2 for p in (0,1)]
        probs=np.exp(1.2*rng.normal(size=n))
        probs/=sum(probs)
        cov=(data*probs)@dag(data)
        val,U=np.linalg.eigh(cov)
        for m in (1,2,3,5):
            keep=U[:,-m:]
            y=(abs(dag(keep)@data)**2).sum(axis=0)
            top=(a+b)*sum(sorted(probs,reverse=True)[:m])
            total=np.dot(y,probs)
            assert max(y)<=1+1e-10 and sum(y)<=(a+b)*m+1e-9 and total<=top+1e-10
            near(total,sum(val[-m:]))
            yield n,d,m,a,b,sum(y),total,top

def oscillations():
    yield "m roots phase late_delay linear quadratic real_split sign_changes".split()
    # Finite Fourier sums. Early terms have delay below the window support.
    # The other terms and their pairwise sums lie strictly above it.
    x=np.linspace(-16,16,32769)
    dx=x[1]-x[0]
    for m in (8,12,16):
        early=.013*np.exp(-.25j*x)+.017j*np.exp(-.11j*x)
        for k,phase in product((0,1,3),(.0,.71,1.9)):
            delay=6*m+12
            G=early+np.exp(-1j*delay*x)+.1j*np.exp(-1j*(delay+1)*x)
            W=np.sinc(x/np.pi)**(2*m)
            for root in np.linspace(-.8,.5,k):
                W*=np.sin(x-root)
            l=abs(np.sum(W*(G-early))*dx)
            q=abs(np.sum(W**2*(G**2-early**2))*dx)
            z=G*np.exp(1j*phase)
            err=abs(np.sum(W**2*(2*z.real**2-abs(G)**2-(z*z).real))*dx)
            near(l+q+err,tol=1e-9)
            s=np.sign(z.real[abs(x)<=1])
            flips=sum(s[1:]!=s[:-1])
            assert flips>k
            yield m,k,phase,delay,l,q,err,flips

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--tables",nargs="+")
    args=parser.parse_args()
    for source in (gram,carrier,poisson,poles,packing,rigidity,diagonal,frame,rankbudget,oscillations):
        if not args.tables or source.__name__ in args.tables:
            store(source.__name__,source(),args.save)
