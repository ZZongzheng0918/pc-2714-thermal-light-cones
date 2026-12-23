"""Independent small-system diagnostics for note 60."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import *

def projection(n,J,fields,outer,beta,steps=20):
    # Group the arbitrary and the Gibbs sites; use physical ordering for the ODE.
    ext=list(outer)
    mid=sorted(set(range(n))-set(outer))
    perm=ext+mid
    H=sum(J.values())+sum(fields)
    K=sum(M for (i,j),M in J.items() if (i in mid)!=(j in mid))
    F=H-K
    def gen(t):
        e,u=np.linalg.eigh(F+t*K)
        r=beta*(e[:,None]-e)/4
        weight=np.divide(np.tanh(r),r,out=np.ones_like(r),where=abs(r)>1e-13)
        return (-beta/4)*u@(weight*(dag(u)@K@u))@dag(u)
    S=np.eye(2**n)
    dt=1./steps
    A=gen(0)
    for j in range(steps):
        B=gen((j+.5)*dt)
        C=gen((j+1)*dt)
        v1=A@S
        v2=B@(S+dt*v1/2)
        v3=B@(S+dt*v2/2)
        v4=C@(S+dt*v3)
        S=S+dt/6*(v1+2*v2+2*v3+v4)
        A=C
    full=S@gibbs(F,beta)@dag(S)
    error=norm(full/norm(full)-gibbs(H,beta))
    assert error<5e-8
    a=2**len(ext)
    b=2**len(mid)
    order=np.arange(2**n).reshape((2,)*n).transpose(perm).ravel()
    inv=np.argsort(order)
    R=sum([fields[i] for i in mid]+[M for (i,j),M in J.items() if i in mid and j in mid])
    root=gibbs(R[np.ix_(order[:b],order[:b])],beta)
    cols=[]
    for x in np.eye(a*a):
        M=np.kron(x.reshape(a,a),root)[np.ix_(inv,inv)]
        cols.append((S@M@dag(S)).ravel())
    return np.linalg.qr(np.stack(cols,axis=1),mode="reduced")[0],error


def currents():
    yield ["beta","first_probe","time","transport","odd_vector","odd_scalar","spectrum","gap_weight","abs_current"]
    n=4
    ops,J,fields=chain(n,2.5,-.8)
    H=sum(fields)+sum(J.values())
    E,U=np.linalg.eigh(H)
    basis=np.kron(U,U.conj())
    y=(E[:,None]-E[None,:]).ravel()
    diff=y[None,:]-y[:,None]
    step=np.exp(1j*y)
    for beta in (.27,.84):
        O=gibbs(H,beta)
        pr=[]
        errors=[]
        for i in range(1,4):
            V,err=projection(n,J,fields,range(i),beta)
            pr.append(dag(basis)@V@dag(V)@basis)
            errors.append(err)
        A=(pr[2]-pr[1])@(step[:,None]*pr[0])
        C=(pr[2]-pr[1])@(step.conj()[:,None]*pr[0])
        R=2*(step.conj()[:,None]*A-C*step[None,:])
        for which in (0,1,2):
            sign=-1 if which==1 else 1
            x=dag(basis)@(ops[0][which]@O).ravel()
            def hist(t):
                phase=np.exp(1j*(t-.5)*y)
                return phase.conj()*(R@(phase*x))
            for t in (0.,.151,1.75,8.,43.):
                a,b=hist(t),hist(-t)
                sc=abs(np.vdot(x,a+b).real)
                parity=norm(a+sign*b.conj())
                gap=(abs(diff)>.17)&(abs(diff)<3.)
                phase=np.exp(1j*(t-.5)*diff)
                direct=hist(t)
                decomp=(R*phase*gap)@x+(R*phase*(~gap))@x
                err=norm(direct-decomp)
                assert max(err,parity,sc)<2e-10
                yield [beta,which,t,max(errors),parity,sc,err,norm((R*phase*gap)@x),abs(np.vdot(x,a).real)]

def scales():
    from scipy.optimize import minimize_scalar
    from scipy.special import roots_legendre
    yield ["dilation","maximum","height","pulse","stationary_error","step_error","relative_step_error","late_ratio"]
    z,a=roots_legendre(280)
    u=1.5+z*.5
    g=np.exp(-1/(1-z*z))
    b=u*g
    for tau in (4.,8.,16.,32.,64.,128.,256.,512.):
        f=lambda t:tau*(1-np.exp(-(t/tau)**2))
        df=lambda t:2*t/tau*np.exp(-(t/tau)**2)
        avg=lambda s: .5*np.dot(a,g*f(s*u))
        opt=minimize_scalar(lambda s:-avg(s)/np.sqrt(s),bounds=(1,4*tau),method="bounded",options={"xatol":1e-10})
        S=opt.x
        V=avg(S)/S
        pulse=lambda r:.5*np.dot(a,b*(f(S*(u+r)+.5)-f(S*(u+r)-.5)))
        exact=.5*np.dot(a,b*df(S*u))
        stationary=abs(exact-V/2)
        err=abs(exact-pulse(0.))
        late=pulse(4.)/V
        assert stationary<1e-7 and err*tau**2<1. and 0<=late<.01
        yield [tau,S,V,pulse(0.),stationary,err,err/V,late]

def forward():
    # Q(z)=1+z already contracts on this smaller test arc.
    import math
    import mpmath as mp
    yield ["minimum_delay","N","degree","mass","max_polynomial","mean_sign","identity_error"]
    with mp.workdps(74):
        for l in (1,3,5,7):
            for n in (6,9,12,15):
                coeff=[0]+[math.comb(n,k) for k in range(1,n+1)]
                pol=np.array([1],dtype=object)
                for _ in range(l):
                    pol=np.convolve(pol,np.array(coeff,dtype=object))
                pol[0]=1
                assert all(v>=0 for v in pol) and min(i for i in range(1,len(pol)) if pol[i])==l
                mass=sum(pol)-1
                maxp=mp.mpf(0)
                err=mp.mpf(0)
                results=[]
                for j in range(19):
                    theta=mp.mpf('2.74')+mp.mpf('.34')*j/18
                    z=mp.exp(-1j*theta)
                    val=mp.polyval(list(reversed(pol)),z)
                    exact=1+((1+z)**n-1)**l
                    err=max(err,abs(val-exact))
                    maxp=max(maxp,abs(val))
                    results.append(mp.re(val-1)/mass)
                assert maxp<mp.mpf('.04') and max(results)<0 and err<mp.mpf('1e-36')
                yield [l,n,len(pol)-1,float(mass),float(maxp),float(max(results)),float(err)]

def signed():
    # Images of the signed unit-mass ball are the convex hull of ordered pairs.
    from scipy.optimize import minimize
    yield ["seed","K","power","p","max_residual","oscillation","lower_violation","tv","variation_bound"]
    for seed in range(6):
        rng=np.random.default_rng(20+seed)
        vectors=rng.normal(size=(5,8))*.15
        vectors[:,0]=1.+np.linspace(0,.12,5)
        for k in (1.5,3.,7.,12.,24.):
            a=(k-1)/2
            points=((1+a)*vectors[:,None,:]-a*vectors[None,:,:]).reshape(-1,8)
            fun=lambda w:.5*norm(w@points)**2
            sol=minimize(fun,np.ones(25)/25,jac=lambda w:points@(w@points),
                         method="SLSQP",bounds=[(0.,1.)]*25,
                         constraints={"type":"eq","fun":lambda w:w.sum()-1,"jac":lambda w:np.ones(25)},
                         options={"ftol":1e-13,"maxiter":1200})
            assert sol.success,sol.message
            weights=sol.x.reshape(5,5)
            mu=(1+a)*weights.sum(axis=1)-a*weights.sum(axis=0)
            y=mu@vectors
            assert norm(y-sol.x@points)<1e-8 and abs(mu.sum()-1)<1e-8 and norm(mu,1)<=k+1e-7
            M=np.dot(y,y)
            overlaps=vectors@y
            osc=np.ptp(overlaps)
            gap=M-min(points@y)
            bound=(min(overlaps)-M)/a
            assert gap<3e-6 and min(overlaps)>M-3e-6 and osc<=bound+2e-5
            yield [seed,k,M,overlaps[0],abs(gap),osc,max(0.,M-min(overlaps)),norm(mu,1),bound]

def ranks():
    yield ["size","trial","discarded","M","P","nuclear_tail","raw_squared_tail","cost","cs_bound","dual_norm"]
    for n in (12,24,48,96):
        rng=np.random.default_rng(712+n)
        X0=np.linalg.qr(rng.normal(size=(2*n,n)))[0]
        for t in range(3):
            weights=rng.uniform(.45,1.,size=n)
            Y0=X0*weights
            H0=X0*(weights+(1-weights)*rng.uniform(size=n))
            M=norm(Y0)**2
            P=np.vdot(Y0,X0).real
            u,s,v=np.linalg.svd(Y0,full_matrices=False)
            j=np.linalg.svd(H0,compute_uv=False)
            for k in (0,n//12,n//4):
                projection=u[:,:k]@dag(u[:,:k])
                rem=np.vdot(Y0,(np.eye(2*n)-projection)@X0).real
                cost=abs(P-rem)
                bound=np.sqrt(k*M)
                low=np.vdot(Y0,H0).real-bound
                assert rem<=s[k:].sum()+1e-9 and cost<=bound+1e-9
                assert M*np.dot(j[k:],j[k:])+1e-9>=max(low,0)**2
                yield [n,t,k,M,P,s[k:].sum(),np.dot(j[k:],j[k:]),cost,bound,norm(X0,2)]

def separated():
    # Probability bounds for one real Gaussian (separation test, no frequency claim).
    from scipy.special import ndtr
    yield ["log2_width","fraction_lag","near_mass","far_mass","density_bound","ratio"]
    for power in range(12,109,6):
        d=2.**power
        H=d**.5
        a=d**(1/3)
        b=d**.25
        for f in (-1.,-.01,0.,.01,1.):
            center=f*H-b
            near=ndtr((b-center)/a)-ndtr((-b-center)/a)
            far=ndtr((-2*H-center)/a)+ndtr((center-2*H)/a)
            budget=2*b/(np.sqrt(2*np.pi)*a)
            assert near<=budget+1e-12 and far<=2*ndtr(-H/(2*a))+1e-12
            yield [power,f,near,far,budget,near/budget]

def bands():
    yield ["count","offset","total","remote","near","near_bound","factorization"]
    for count in (4,7,12,20,50,80):
        y=np.arange(count)
        mask=abs(y[:,None]-y[None,:])>=2
        for t in (0.,.2,.55,1.,1.6,2.9):
            a=np.cos(.2*y)+2
            b=np.cos(.1*y+t)+2*np.cos(t)
            prod=a[:,None]*b
            total=a.sum()*b.sum()
            remote=prod[mask].sum()
            near=prod[~mask].sum()
            bound=3*norm(a)*norm(b)
            err=abs(total-remote-near)
            assert err<1e-9 and abs(near)<=bound+1e-9
            yield [count,t,total,remote,near,bound,err]

def spectral():
    # Exact expansion of a real odd finite spectrum. Compare a common low-pass
    # with a width-specific pass and test a positive shift polynomial on the band.
    yield ["columns","R","raw_frobenius","after_common","time_parity","synthesis","pulse","spectral_reverse"]
    for n in (6,12,24,48):
        rng=np.random.default_rng(63+n)
        U=np.linalg.qr(rng.normal(size=(n,n)))[0]
        freq=np.linspace(2.75,3.05,n)
        amps=U@np.ones(n)/np.sqrt(n)
        phase=lambda s:np.sin(freq*s)
        A=lambda s:U*phase(s)
        t=.56
        pulse=amps@A(t)@np.ones(n)
        target=amps@U@(np.exp(1j*t*freq)*((1+np.exp(1j*freq))**10-1)).imag
        assert target<=-.99*pulse
        for R in (.1,.25,.34,.355,.37,1.):
            raw=A(t)
            slow=raw*(R*freq<=1.)
            parity=norm(A(-t)+raw)
            assert norm(slow,2)<=1+1e-10 and parity<1e-12
            yield [n,R,norm(raw),norm(slow),parity,norm(raw,2),pulse,target]

def lattice():
    # Finite-regularity analogue of the Schwartz construction. sinc^32 has
    # frequency support [-1.28,1.28]. The polynomial preserves that support.
    import mpmath as mp
    yield ["min_lag","N","lambda","zeros","mean_error","relative_error","common_lag","flips","negative_sum"]
    with mp.workdps(56):
        samples=list(range(1,1651))
        p=[mp.sinc(mp.mpf('.04')*x)**32 for x in samples]
        freq=[mp.mpf('2.75')+mp.mpf('.025')*j for j in range(13)]
        cosines=[[mp.cos(f*x) for x in samples] for f in freq]
        for L in (1,2,3,4):
            weight=[y*mp.fprod((x*x-j*j)**2 for j in range(1,L)) for x,y in zip(samples,p)]
            mass=sum(weight)
            lam=mp.fprod(j**4 for j in range(1,L))/(2*mass)
            assert mass>0 and all(x==0 for x in weight[:L-1])
            errors=[abs(mp.fdot(weight,c)/mass+lam) for c in cosines]
            err=max(errors)
            assert err<lam*mp.mpf('1e-12'),(L,err,lam)
            for N in (8,16,24,48,80):
                init=np.ones(N)/np.sqrt(N)
                freqs=2.75+.025*(np.arange(N)%13)
                trial=np.arange(L,150)
                terms=np.cos(trial[:,None]*freqs)*init
                mask=abs(np.arange(N)[:,None]-np.arange(N)[None,:])>=max(2,N//5)
                coef=init@mask
                i=np.argmin(terms@coef)
                final=init[:,None]*terms[i]
                flips=mask&(final<0.)
                assert (terms@coef)[i]<0 and flips.sum()>=N**2/4
                yield [L,N,float(lam),L-1,float(err),float(err/lam),trial[i],flips.sum(),-final[flips].sum()]

def spinclock():
    from scipy.special import gammaln
    yield ["N","q","beta","tail","input_norm_error","early_norm","mean_fraction","pulse_norm","variation","step_error"]
    for N in (16,32,64,128,256,512):
        # The clock algebra works for any q with sufficient degeneracy.
        # q and N are varied separately to avoid needing towers of sites.
        theta=np.linspace(-np.pi,np.pi,4096,endpoint=False)
        js=np.arange(-N//2,N//2+1)
        n=N**4
        cos=np.cos
        def a(x):
            y=cos(x)
            return np.exp(1+1/np.minimum(-1e-7,y))
        def compressed(y):
            return np.fft.fft(y)[js%len(y)]/len(y)
        for q in (2,5,10):
            omega=np.sqrt(q)/n
            def diff(x):
                u,v=cos(x-omega/2),cos(x+omega/2)
                direct=(a(x-omega/2)-a(x+omega/2))/omega
                good=(u<-.001)&(v<-.001)
                z=-2*np.sin(x[good])*np.sin(omega/2)/(u[good]*v[good])
                direct[good]=np.exp(1+1/u[good])*(-np.expm1(-z))/omega
                return direct
            for beta in (.27,.84):
                b=gammaln(N+1)-gammaln(N/2+js+1)-gammaln(N/2-js+1)+beta*omega*js/2
                vec=np.exp(.5*(b-max(b)))
                vec/=norm(vec)
                coeff=np.zeros(len(theta),complex)
                coeff[js%len(theta)]=vec*(-1.)**js
                psi=np.fft.ifft(coeff)*len(theta)
                density=abs(psi)**2
                normerr=abs(density.mean()-1.)
                tail=np.mean(density*(abs(theta)>1.))
                early=norm(compressed(psi*diff(theta)))
                phase=2.38
                now=compressed(psi*diff(theta-phase))
                change=norm(now-compressed(psi*diff(theta-phase-10*omega)))
                F=lambda u:np.mean(density*a(theta-u))
                mean=np.mean([F(z) for z in np.linspace(0,np.pi,41)])
                err=abs(np.sqrt(q)*np.mean(density*diff(theta-phase))-
                        n*(F(phase+omega/2)-F(phase-omega/2)))/n
                assert normerr<2e-12 and mean>.12 and norm(now)>.5 and err<2e-14
                assert change<100*omega and early<.1
                yield [N,q,beta,tail,normerr,early,mean,norm(now),change,err]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for f in (currents,scales,forward,signed,ranks,separated,bands,spectral,lattice,spinclock):
        store(f.__name__,f(),args.save)
