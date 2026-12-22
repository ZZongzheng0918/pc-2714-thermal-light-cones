"""Exact exponent checks and numerical matrix diagnostics for note 57."""
import sys
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, dag, chain, unitary, gibbs, norm, store, argparse


def exponents():
    yield ["u","previous","threshold","q","ell","power","mesh","min_margin"]
    for i in range(1,500):
        u=Q(i,1000)
        p=1+u
        b=Q(1,2)-u
        sig=Q(1,2)+u
        old=b*(1-u)
        q0=u/(1-u)
        g=min(p/2,(2+4*u)/5)/(1-u)
        end=max((b-u*u)/p,b/(p+u*g))
        assert 0<end<old
        qmax=min(g,u*p/(b-u*u)) if b>u*u else g
        assert b/(p+u*qmax)==end
        for f in (Q(1,2),Q(9,10),Q(99,100)):
            q=q0+(qmax-q0)*f
            lo=max(2*q/p,(1+5*q/2)/(p+1),q/sig,(q-1)/(2*u))
            ell=(lo+1/(1-u))/2
            n=1
            while True:
                e=(q-q0)/n
                margin=min(p+u*(x-e)-b*(x/u+2*e) for x in (q0+e,q))
                if margin>0:
                    break
                n*=2
                assert n<10**9
            theta=b/(p+u*q)
            gaps=[p*ell-2*q,(p+1)*ell-1-5*q/2,sig*ell-q,
                  sig*(1+q)-3*q/2,1-ell*(1-u),1+q-ell,q/u-1-q,
                  1-q+2*u*ell,margin,e/u-2*e,theta-end,old-theta]
            assert min(gaps)>0
            yield list(map(float,[u,old,end,q,ell,theta,n,min(gaps)]))


def delays():
    yield ["step","input","advance","target","layers","margin","min_slack"]
    a=Q(52,100)
    for j in range(71):
        if j==0:
            v,target=Q(32,100),Q(33,100)
        else:
            v,target=a*4/5,a*9/10
        k=-(-(2*(1-v))//v)
        B=1+v
        lam=1+3*v/4
        star=1+v/4
        stop=(1+v)/2
        h=v/64
        inc=(1-v)/(2*k)
        margin=B-(1-7*v/16)*(1+a)
        gaps=[margin,target-v,a-target,stop-1-h+star/2,B-stop-star/2,
              2*lam-B-1,5*lam/2-B-stop-1,2*star-1-stop,
              B+star-2,v-h,3*star/2-1,2*star-1-2*v/100]
        # All layer slacks below are affine in r, so both endpoints suffice.
        for i in {0,k-1}:
            r=i*inc
            tau=1-r
            m=v+2*r
            d=tau-7*v/16
            theta=1-v/32
            gaps.extend([d,d-1-h+m/2,tau-inc-1-h+m/2,2*(B-d)-m,
                         B-d*(1+a),B-tau-m/2,theta*(B-m)+m/2-tau,
                         stop-h-m/2,m/2-h-v/4])
        assert min(gaps)>0 and inc<=v/4
        yield list(map(float,[j,a,v,target,k,margin,min(gaps)]))
        a=target


def lag_grid():
    yield ["log2d","epsilon","extra_widths","log2F","log2H","old_log2H",
           "frame_cost_ratio","advance_exponent"]
    for i in range(128,513,4):
        logd=i*np.log(2.)
        L=1+np.logaddexp(np.log(2.),logd)
        j=int(np.floor(np.exp(logd-14*np.log(L))))
        assert j>0
        logF=np.log(np.ceil(2.**i*L**8))+j*np.log(2.)
        ratio=(1+np.logaddexp(np.log(2.),logF))/np.exp(logd-12*np.log(L))
        assert ratio<1.
        for eps in (.01,.125,.25,.4):
            gain=(1-eps)*(1+eps/2)
            assert gain<1 and (1-eps)*logF>4*logd/3-16*np.log(L)
            yield [i,eps,j.bit_length(),logF/np.log(2.),(1-eps)*logF/np.log(2.),
                   (4*logd/3-16*np.log(L))/np.log(2.),ratio,gain]


def power(H,z):
    vals,U=np.linalg.eigh(H)
    assert min(vals)>0
    return (U*np.exp(z*np.log(vals)))@dag(U)


def singular(A,z):
    U,d,V=np.linalg.svd(A,full_matrices=False)
    return (U*np.exp(z*np.log(d)))@V


def matlog(H):
    vals,U=np.linalg.eigh(H)
    assert min(vals)>0
    return (U*np.log(vals))@dag(U)


def grad(A,G):
    return (matlog(A@dag(A))-matlog(G))@A


def entropy(A,G):
    return np.vdot(A,grad(A,G)).real


def row(A,c):
    return A.reshape(2**c,-1,A.shape[1]).transpose(1,0,2).reshape(
        A.shape[0]//2**c,-1)


def unrow(A,c):
    return A.reshape(A.shape[0],2**c,-1).transpose(1,0,2).reshape(
        A.shape[0]*2**c,-1)


def orbit():
    yield ["n","alpha","field","beta","time","input_cut","output_cut",
           "delta","strip_slope_error","gain_derivative_error",
           "pulled_gradient_error","imaginary_bound_ratio"]
    rng=np.random.default_rng(271457)
    for n in (3,4,5):
        size=2**n
        for alpha in (2.1,2.25,2.5):
            for field in (.35,1.17):
                def build(n):
                    ops,bonds,fields=chain(n,alpha,field)
                    return sum(bonds.values())+sum(fields)+.13*ops[-1][1]
                H=build(n)
                _,bonds,_=chain(n,alpha,field)
                V=bonds[0,n-1]
                Z=rng.normal(size=(size,size))+1j*rng.normal(size=(size,size))
                Z=Z/norm(Z)
                for beta in (.6,1.3):
                    for t in (-.77,.14,1.05):
                        U=unitary(H,t)
                        for x,y in ((0,1),(1,1),(1,2)):
                            G=gibbs(build(n-x),beta)
                            G=G@G
                            J=gibbs(build(n-y),beta)
                            J=J@J
                            A=row(Z,x)
                            B=row(U@Z,y)
                            delta=entropy(B,J)-entropy(A,G)
                            def scalar(z):
                                C=unrow(power(G,z)@singular(A,1-2*z),x)
                                D=power(J,-z)@row(U@C,y)
                                return np.vdot(singular(B,1+2*z.conjugate()),D)
                            eps=2e-6
                            err=abs((scalar(eps)-scalar(-eps))/(2*eps)-delta)
                            Y=dag(U)@unrow(grad(B,J),y)-unrow(grad(A,G),x)
                            def gain(h):
                                C=unitary(V,h)@Z
                                return entropy(row(U@C,y),J)-entropy(row(C,x),G)
                            eg=abs((gain(eps)-gain(-eps))/(2*eps)
                                   -2*np.vdot(Y,1j*V@Z).real)
                            def pulled(z):
                                C=unrow(power(J,z)@singular(B,1-2*z),y)
                                return power(G,-z)@row(dag(U)@C,x)-singular(A,1-2*z)
                            ep=norm((pulled(eps)-pulled(-eps))/(2*eps)+row(Y,x))
                            ratio=norm(pulled(.31j))**2/(4*.31*(entropy(A,G)+entropy(B,J)+4))
                            assert max(err,eg,ep)<2e-7 and ratio<=1+1e-10
                            yield [n,alpha,field,beta,t,x,y,delta,err,eg,ep,ratio]


def insertion():
    yield ["row_dim","wing_dim","width","weight","input_cost","filtered_cost",
           "mixture_cost","domination_error","extraction_slack"]
    rng=np.random.default_rng(157)
    for n in (2,3,4):
        for w in (2,3):
            for trial in range(12):
                def random(d):
                    return rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
                def state(d):
                    M=random(d)
                    M=M@dag(M)+np.eye(d)
                    return M/np.trace(M)
                d=n*w
                X=random(d)+2*np.eye(d)
                X=X/norm(X)
                G=state(n)
                J=state(w)
                R=np.kron(G,J)
                F=(X@dag(X)).reshape(n,w,n,w).trace(axis1=0,axis2=2)
                S=np.kron(G,F)
                sig=dag(X)@X
                cost=entropy(X,R)
                for scale in (.25,1.,4.):
                    phases=[power(S,-1j*t/scale)@X@power(sig,1j*t/scale)
                            for t in (-1.1,-.38,0.,.38,1.1)]
                    avg=sum(phases)/len(phases)
                    mix=sum(M@dag(M) for M in phases)/len(phases)
                    mass=norm(avg)**2
                    out=mass*entropy(avg/np.sqrt(mass),R)
                    dom=np.linalg.eigvalsh(mix-avg@dag(avg)).min()
                    cm=entropy(power(mix,.5),R)
                    slack=cm+np.log(2)-out
                    assert dom>=-1e-10 and slack>=-1e-10 and cm<=cost+1e-10
                    assert max(abs(entropy(M,R)-cost) for M in phases)<1e-9
                    yield [n,w,scale,mass,cost,out,cm,max(0.,-dom),slack]


def marker():
    # Enumerate the full tracial law and every interval of sign sites.
    yield ["m","sites","first","last","suffix_cut","mass","suffix_kl",
           "binary_bound","projection_error","tail_kl"]
    for m,N in ((1,2),(2,4),(3,4),(4,3)):
        n=N*(m+1)+1
        data=np.arange(2**n)
        winner=np.zeros_like(data)
        B=np.zeros_like(data)
        bits=lambda j:(data>>(n-j))&1
        for i in range(1,N+1):
            j=(m+1)*i
            take=(winner==0)&(((data>>(n-j+1))%2**m)==0)
            winner[take]=i
            B[take]=2*bits(j)[take]-1
        B[winner==0]=2*bits(n)[winner==0]-1
        assert B.sum()==0 and np.all(B**2==1)
        def proj(j):
            return np.repeat(B.reshape(-1,2**(n-j)).mean(axis=1),2**(n-j))
        for a in range(1,N+1):
            for b in range(a,N+1):
                lo,hi=(a-1)*(m+1),b*(m+1)
                selected=(winner>=a)&(winner<=b)
                actual=proj(hi)-proj(lo)
                err=np.max(np.abs(actual-B*selected))
                assert err==0
                mass=selected.mean()
                pred=sum(2.**(-m)*(1-2.**(-m))**(i-1) for i in range(a,b+1))
                assert mass==pred
                def kl(j):
                    counts=selected.reshape(-1,2**(n-j)).sum(axis=0)
                    p=counts[counts>0]/counts.sum()
                    return np.sum(p*np.log(p*len(counts)))
                tail=kl(hi)
                assert abs(tail)<1e-12
                for c in range(lo,hi-1):
                    event=np.zeros_like(selected)
                    for i in range(a,b+1):
                        j=i*(m+1)
                        r=min(m,j-1-c)
                        if r>0:
                            event|=((data>>(n-j+1))%2**r)==0
                    ref=event.mean()
                    cond=event[selected].mean()
                    lower=cond*np.log(1/ref)-np.log(2.)
                    D=kl(c)
                    assert D>=lower-1e-12 and D<=-np.log(mass)+1e-12
                    yield [m,n,a,b,c,mass,D,lower,err,tail]


def marker_scales():
    # Analytical bounds in log space. No matrix of exponential dimension.
    yield ["log2m","log2d","lag_power","logF_over_m","entropy_per_bit",
           "cap_margin_per_m","log_mass_upper_over_m"]
    for j in range(150,451,10):
        m=2.**j
        for i in (j//2,j*3//4,j-1):
            d=2.**i
            L=1+np.log(2+d)
            logF=np.log(np.ceil(d*L**8))+np.floor(d/L**14)*np.log(2.)
            logcount=np.logaddexp(0,logF+np.log(1024.)-np.log(m+1))
            # For any tested R between d and 2*F, split into R<=m and R>m.
            marker_rate=min(np.log(2.)-np.log(1025.)/d,np.log(2.)-logcount/m)
            bound=marker_rate/64-np.log(2.)/d
            upper=-np.log(2.)+logcount/m
            margin=-upper-d/(m*L**12)
            assert bound>L**(-12) and margin>0
            yield [j,i,.75,logF/m,bound,margin,upper]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for f in (exponents,delays,lag_grid,orbit,insertion,marker,marker_scales):
        store(f.__name__,f(),args.save)
