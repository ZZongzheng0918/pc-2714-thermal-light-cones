"""Tests for signed returns and weak receiver directions. No remote data or external solver."""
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


def tail(e,z,tau,delay=0):
    c=z-1j*(e[None,:]-e[:,None])
    return 1j*(np.exp(-delay*c)/c).imag/tau

def atoms(e,z,tau):
    a=tau/8
    m=(z*a/np.sinh(z*a))**2*np.sinh(2*z*a)/(2*z*a)
    c=tau**2*z*z/m
    return c*(1+(np.sin(a*(e[None,:]-e[:,None]))/np.sinh(z*a))**2)

def herm(A):
    return (A+dag(A))/2

def value(K,p):
    # A feasible trace cost and its common diagonal majorant on the simplex.
    y=np.sqrt(p)
    g=np.zeros(len(p))
    f=0.
    for T in K:
        M=herm(y[:,None]*T*y)
        d,U=np.linalg.eigh(M)
        f+=sum(abs(d))
        g+=((abs(U)**2)@abs(d))/p
    assert abs(g@p-f)<1e-8
    return f,g

def search():
    yield "case field beta T tau delay step cost best upper average signed deferral early ode".split()
    c=0
    for h in (.06,.21,.53,.9,1.41):
        for beta in (.16,.35,.51,.77,.94):
            v,e,Q,err=make(4,h,beta)
            assert err<1e-8
            for T,ratio,delay_ratio in ((1.2,.23,0.),(3.,.18,.05),(4.,.1,.25),(6.,.07,.5)):
                c+=1
                z,tau,delay=4/T,T*ratio,T*delay_ratio
                r=np.linspace(-tau,tau,13)
                W=v[:,None]*np.exp(1j*np.outer(e,r))
                K=[]
                F=tail(e,z,tau,delay)
                for i in range(2):
                    A=Q[i]@W
                    M=Q[i+1]*F
                    K.append(herm(dag(W)@M@W-dag(A)@M@A))
                K[0]-=K[1]
                early=max(norm(q@W,axis=0).max() for q in Q)
                signed=sum(np.diag(t).real.mean() for t in K)
                p=np.ones(len(r))/len(r)
                init=value(K,p)[0]
                best=0.
                upper=np.inf
                for k in range(1,101):
                    f,g=value(K,p)
                    best=max(best,f)
                    upper=min(upper,max(g))
                    assert best<=upper+1e-8
                    yield c,h,beta,T,tau,delay,k,f,best,upper,init,signed,np.exp(-delay*z),early,err
                    # Multiplicative update with a small positive floor.
                    p=p*np.sqrt(np.maximum(g,1e-15))
                    p=.99999*p/p.sum()+.00001/len(p)

def samples():
    yield "case dimension tau delay variation bound matrix_error split_error".split()
    rng=np.random.default_rng(7301)
    nodes,w=np.polynomial.legendre.leggauss(80)
    for k in range(100):
        n=12
        e=rng.uniform(-3,3,n)
        v=rng.normal(size=n)
        v/=norm(v)
        U=np.linalg.qr(rng.normal(size=(n,n)))[0]
        tau=rng.uniform(.2,2.)
        p=rng.dirichlet(np.ones(9))
        r=rng.uniform(-tau,tau,len(p))
        W=v[:,None]*np.exp(1j*np.outer(e,r))*np.sqrt(p)
        D=rng.uniform(.1,2.3)
        length=rng.uniform(.1,2.)
        x=e[None,:]-e[:,None]
        # Odd packet equal to 1 on [D,D+length], reflected with a minus sign.
        T=1j*length/tau*np.sin((D+length/2)*x)*np.sinc(x*length/(2*pi))
        A=0.
        for col in U.T:
            P=np.outer(col,col)
            A+=trnorm(dag(W)@(T*P)@W)
        assert A<=4+1e-9
        P=U[:,:4]@U[:,:4].T
        M=dag(W)@(T*P)@W
        def cross(t):
            X=np.exp(1j*t*e)[:,None]*W
            return dag(X)@P@X
        err=norm(cross(.3)-np.array([[cross(-.3-r[i]-r[j])[i,j] for j in range(9)] for i in range(9)]))
        # Reconstruct (split) independently by integration over the jump intervals.
        J=np.zeros_like(M)
        for pt,sign in [(D,1.),(D+length,-1.),(-D,1.),(-D-length,-1.)]:
            for i,shift in enumerate(r):
                times=pt-shift*(nodes+1)/2
                C=np.exp(1j*times[:,None]*e)*W[:,i]
                vals=((C.conj()@P)*np.exp(1j*times[:,None]*e))@W
                J[i]-=sign*shift/2*(w@vals)
        split=norm((J+dag(J))/(4*tau)-M)
        assert max(split,err)<1e-10
        yield k,n,tau,D,A,4,err,split

def witness():
    yield "case modes b receiver mass full_norm joint_leak response normalized translated_error".split()
    for m in (48,64,80,96,112,128,144,160,176,192):
        e=2*pi*np.fft.fftfreq(m)
        v=(1+np.cos(e))/np.sqrt(m)
        b=1./m
        tau=4.
        x=v/(1-np.exp(-b+1j*e))
        x/=norm(x)
        Y=np.outer(x,x.conj())
        Y=(Y-Y.conj())/2
        phi=atoms(e,2*b,tau)
        F=tail(e,2*b,tau)
        D=phi*Y
        basis=np.exp(1j*np.outer(e,np.arange(m)))/np.sqrt(m)
        dist=np.minimum(np.arange(m),m-np.arange(m))
        assert norm(Y)>1e-3
        for h in range(10):
            j=m//6+h*(m//3-m//6)//9
            B=basis[:,dist>=j]
            Q=(B@dag(B)).real
            leak=trnorm(Q@D@Q)
            response=np.vdot(Y,phi*F*Q).real
            error=max(norm(Q@((np.exp(1j*t*e)-np.exp(b*t))*x)) for t in np.linspace(-1.,1.,9))
            assert leak<2e-9 and response>0 and error*m*m<30
            yield m*10+h,m,b,j,norm(Q@x)**2,norm(Y),leak,response,response/(2*b*tau),error

def bands():
    yield "case cuts dimension nesting_defect operator_sum bound repeated shifted_mass soft_error".split()
    rng=np.random.default_rng(7302)
    for k in range(100):
        n=int(rng.integers(8,17))
        m=n//2
        E=np.eye(n+1)
        V=np.linalg.qr(rng.normal(size=(n+1,m)))[0]
        # Closely spaced, deliberately nonnested neighbors with a real rotation.
        Q=[]
        for j in range(n):
            left=E[:,:j+1].copy()
            angle=.125*2**(j-n)*rng.uniform(-1,1)
            left[:,j]=np.cos(angle)*E[:,j]+np.sin(angle)*E[:,j+1]
            Q.append(E-left@left.T)
        C=[V.T@f@V for f in Q]
        I=np.eye(m)
        q=4.**(np.arange(n)-n+1)
        defects=np.array([norm(Q[j+1]@(E-Q[j]),2) for j in range(n-1)])
        # Use the actual neighborhood defects in place of a crude uniform upper bound.
        charge=2*sum(defects**2/q[1:])
        total=np.zeros((m,m))
        previous=None
        low=0.
        eps=0.
        gap=rng.uniform(-1,1,m)
        x=rng.normal(size=m)
        x/=norm(x)
        rho=np.outer(x,x)/(1+(gap[:,None]-gap)**2)
        shifted=0.
        for j,(c,t) in enumerate(zip(C,q)):
            d,U=np.linalg.eigh(c)
            band=U[:,(d>=.25*t)&(d<=2*t)]
            band=band@band.T
            total+=band
            low+=sum(d<=t)
            R=1j*rng.uniform(-1,1)*(gap[:,None]-gap)
            shifted+=np.sum(band*rho*np.exp(R)).real
            soft=(U*(t/(t+np.maximum(d,0))))@U.T
            if previous is not None:
                eps=max(eps,np.linalg.eigvalsh(prevband/48+previous-soft)[-1]-2*defects[j-1]**2/t)
            prevband=band
            previous=soft
        top=np.linalg.eigvalsh(total)[-1]
        assert eps<1e-5 and top<=48*(1+charge)+1 and shifted<=np.e*top+1e-8
        yield k,n,m,max(defects),top,48*(1+charge)+1,low,shifted,eps

def shift():
    yield "case sample_count common_error early_bound signed contrast cost".split()
    rng=np.random.default_rng(7303)
    for k in range(100):
        n=14
        e=rng.uniform(-2,2,n)
        v=rng.normal(size=n)
        v/=norm(v)
        u=np.linalg.qr(rng.normal(size=(n,5)))[0]
        F=u@u.T
        r=rng.uniform(-1,1,10)
        p=rng.dirichlet(np.ones(len(r)))
        W=v[:,None]*np.exp(1j*np.outer(e,r))*np.sqrt(p)
        z=rng.uniform(.1,3.9)
        # Overlap of the two causal columns starts at max(-r_i,-r_j).
        G=W.conj().T
        x=e[None,:]-e[:,None]
        M=np.zeros((len(r),len(r)),complex)
        for i in range(len(r)):
            for j in range(len(r)):
                s=max(-r[i],-r[j])
                M[i,j]=(G[i]@(F*z*np.exp((1j*x-z)*s)/(z-1j*x))@W[:,j])*np.exp(-z*(r[i]+r[j])/2)
        assert np.linalg.eigvalsh(M)[0]>-1e-10
        actual=G@(F*tail(e,z,1.))@W
        pred=M*np.sinh(z*(r[:,None]+r)/2)/z
        err=trnorm(pred-actual)
        assert err<=4*np.exp(z)
        yield k,len(r),err,4*np.exp(z),np.trace(actual).real,trnorm(pred),trnorm(actual)


def sustained():
    # The two-time countertest. Size parameter is kernel degree, not chain length.
    from math import lgamma
    yield "case degree L occupied early_max mixed_norm late_power signal_scaled step_scaled filter_error".split()
    N=8192
    t=np.arange(N)*2*pi/N
    f=np.exp(-1/np.maximum(1-((t-.76)/.235)**2,1e-12))
    F=np.fft.fft(f)/N
    c0=2*(F.real-F.imag)
    case=0
    for m in range(24,241,24):
        k=np.arange(-m,m+1)
        coeff=c0[k]*np.array([np.exp(2*lgamma(m+1)-lgamma(m+r+1)-lgamma(m-r+1)) for r in k])
        sel=abs(coeff)>1e-15
        ix=k[sel]
        c=coeff[sel]
        q=np.sqrt(abs(c)/sum(abs(c)))
        v=np.sign(c)*q
        z0=(ix==0).astype(float)
        Q=np.outer(q,q)
        for L in (16,18,20,22,24,26,28,30,32,36):
            case+=1
            T=float(m)**2
            tau=T/L
            z=4/T
            # Remove the common phase from the generator.
            e=ix/T
            phi=atoms(e,z,tau)
            Z=1j*(np.outer(z0,v)-np.outer(v,z0))/(L*L)
            Y=Z/phi
            assert norm(Y)<1
            def sample(x):
                return np.exp(1j*np.outer(x,ix))@(q*v)
            early=max(abs(sample(np.linspace(-4/L,4/L,111))))
            late=np.mean(abs(sample(np.linspace(0,1,301)))**2)
            W=np.exp(1j*np.outer(np.linspace(-.5/L,.5/L,13),ix))*q/np.sqrt(13)
            leak=trnorm(W@Z@dag(W))
            obs=np.vdot(Z,tail(e,z,tau)*Q).real*L
            u=np.exp(1j*e)*q
            step=T*norm(u-q*(q@u))
            err=norm(phi*Y-Z)
            assert leak<=2*early/L**2+1e-12 and late>.001 and obs>.001 and step>.2 and err<1e-10
            yield case,m,L,len(c),early,leak,late,obs,step,err

def recurrence():
    yield "case modes ratio interval early extrapolated upper recurrence_error".split()
    rng=np.random.default_rng(7304)
    for k in range(100):
        m=int(rng.integers(1,8))
        L=rng.uniform(1,6)
        h=1/m
        b=2/L
        roots=np.r_[np.exp(1j*rng.normal(size=m)*h-b*h),np.exp(1j*h)]
        weights=rng.normal(size=m)+1j*rng.normal(size=m)
        weights/=norm(weights,1)
        weights=np.r_[weights,-.36]
        K=int(np.ceil(2*L/h))
        a=(roots[:,None]**np.arange(K+1)).T@weights
        early=max(abs(a[:m+1]))
        numerator=np.convolve(np.poly(roots),a)
        err=max(abs(numerator[m+1:K+1]))
        from math import comb
        upper=early*(m+1)*2**(m+1)*comb(K+m,m)
        assert abs(a[-1])<=upper and err<1e-11
        yield k,m,L,K,early,abs(a[-1]),upper,err


def packed():
    # Full cyclic space of finite chains. Verify the power inequality as a matrix.
    yield "case field beta T tau gaps weak rank minimum_power lower_bound loewner_error mixed_norm singular_scale".split()
    k=0
    for h in (.1,.28,.5,.71,1.1):
        for beta in (.13,.31,.58,.78,.93):
            v,e,(Q,F),err=make(3,h,beta)
            assert err<1e-8
            B=[]
            lam=[]
            for a in np.unique(np.round(e,10)):
                y=v*(np.round(e,10)==a)
                if norm(y)>1e-10:
                    B.append(y/norm(y))
                    lam.append(a)
            U=np.array(B).T
            assert norm(v-U@(U.T@v))<1e-8
            w=np.array(lam)
            x=w[None,:]-w[:,None]
            C=U.T@Q@U
            q=U.T@F@U
            for T,frac in ((1.5,.05),(2.,.15),(3.,.24),(4.,.4)):
                k+=1
                tau=frac*T
                z=4/T
                delay=tau/2
                obs=C*np.sinc(x*tau/(2*pi))
                a,S=np.linalg.eigh(obs)
                dark=S[:,a<.035]
                # Keep empty subspaces in the output; no late lower bound is inferred then.
                A=q*tail(w,z,tau,delay)
                ker=np.exp((-z+1j*x)*delay)/(z-1j*x)
                power=q*ker.real*2/T
                # A^* A <= L^2 exp(-z d) / 8 times the exponentially weighted power.
                factor=(T/tau)**2*np.exp(-z*delay)/8
                delta=max(0.,np.linalg.eigvalsh(dag(A)@A-factor*power)[-1])
                assert delta<1e-8
                d,R=np.linalg.eigh(herm(dag(A@dark)@(A@dark)))
                cut=max(1e-12,.25*d[-1]) if len(d) else 0.
                X=dark@R[:,d>=cut]
                low=np.linalg.eigvalsh(herm(dag(X)@power@X))[0] if X.shape[1] else 0.
                bound=cut/factor if X.shape[1] else 0.
                assert low>=bound-1e-10
                # Factor through a real symmetric set of five independently weighted shifts.
                shifts=tau*np.linspace(-.5,.5,5)
                Z=A/max(norm(A),1e-12)
                gram=sum(C*np.exp(1j*x*t) for t in shifts)/len(shifts)
                rad=posroot(herm(gram).real)
                direct=np.concatenate([Q@(U*np.exp(1j*w*t)) for t in shifts],axis=0)/np.sqrt(len(shifts))
                actual=trnorm(rad@Z@rad)
                D=np.linalg.qr(direct,mode="r")
                assert abs(actual-trnorm(D@Z@dag(D)))<1e-6
                yield k,h,beta,T,tau,len(w),dark.shape[1],X.shape[1],low,bound,delta,actual,np.sqrt(cut)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--record",action="store_true")
    args=a.parse_args()
    for f in [samples,bands,shift,witness,sustained,recurrence,packed,search]:
        store(f.__name__,f(),args.record)
