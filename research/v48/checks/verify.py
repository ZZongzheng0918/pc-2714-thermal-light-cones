"""Recomputation of the twelve finite experiments in note 48."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse
from orbit import real_case
from functools import lru_cache

def herm(x):
    return (x+dag(x))*.5

def op(x):
    return norm(x,2)

def rnd(rng,m,n):
    return (rng.normal(size=(m,n))+1j*rng.normal(size=(m,n)))/np.sqrt(2*m)

def haar(rng,n):
    return np.linalg.qr(rnd(rng,n,n))[0]

def chi(x):
    v=abs(x)-1.
    a=np.exp(-1./np.maximum(1.-v,1.e-8))
    b=np.exp(-1./np.maximum(v,1.e-8))
    return a/(a+b)

def mul(b,p,D,a):
    x=b[:,None]-p
    return D*x*chi(x/a)

def price():
    yield "n condition seed polar_residual decomposition_error price_error eigen_error sign_count".split()
    for n in (3,6,11,17):
        for scale in (1.,5.,50.,1000.):
            for seed in range(9):
                r=np.random.default_rng(48000+seed*13+n)
                q=haar(r,n)
                B=(q*np.geomspace(1.,1./scale,n))@dag(q)
                v=haar(r,n)
                P=(v*(np.linspace(.3,1,n)*(-1.)**np.arange(n)))@dag(v)
                w,s,z=np.linalg.svd(P@B)
                U=w@z
                M=(w*s)@dag(w)
                f=(w*np.sqrt(s))@dag(w)
                g=(w*(1/np.sqrt(s)))@dag(w)
                d,t=np.linalg.eigh(herm(g@P@g))
                vv=f@t
                total=np.sum(abs(d)*norm(vv,axis=0)*norm(B@vv,axis=0))
                e=[norm(U@B@P-M),norm((vv*d)@dag(vv)-P),abs(total-s.sum()),norm(U@B@vv-vv/d)]
                assert max(e)<2e-7
                yield n,scale,seed,*e,(d<0).sum()

def extension(D,R,a):
    # The square-root factor is in the column basis. One explicit skew
    # decomposition suffices for these tests. No optimal norm is inferred.
    k=D.shape[1]
    s,W=np.linalg.eigh(herm(dag(D)@D))
    b=np.sqrt(np.maximum(s,0.)+a**-2)
    B=(W*b)@dag(W)
    iB=(W*(1/b))@dag(W)
    K=dag(D)@R-dag(R)@D
    X=dag(W)@K@W
    Y=W@(X*b[:,None]/(b[:,None]**2+b**2))@dag(W)
    I=np.vstack([D,np.eye(k)/a])@iB
    L=(np.vstack([R,np.zeros((k,k))])-I@Y)@iB
    top=L@dag(I)
    Z=top+dag(top)-I@(dag(I)@L)@dag(I)
    H=Z[:len(D),:len(D)]
    residual=[norm(B@Y-dag(Y)@B-K),norm(dag(I)@I-np.eye(k)),norm(Z-dag(Z)),norm(Z@I-L)]
    e=op(H@D-R)
    bound=op(Y)+op(Z)/a
    assert e<=bound+1.e-6 and max(residual)<5e-6
    return herm(H),residual+[e,bound]

def dilation():
    yield "rows cols a seed rank skew_factor isometry hermitian extension actual_error upper".split()
    for m,k in ((5,9),(11,7),(14,14),(19,23)):
        for a in (1.,4.,20.,100.):
            for seed in range(6):
                r=np.random.default_rng(1200+11*seed)
                D=rnd(r,m,k)
                D[:,-1]=D[:,0]
                D[:,1]*=1e-7
                p=np.arange(k)
                b=np.linspace(0,k,m)
                D0=D*chi((b[:,None]-p)/a)
                R=mul(b,p,D,a)
                g=dag(D0)@D0
                K=dag(D0)@R-dag(R)@D0
                assert norm(K-g*(p[:,None]-p))<1e-9
                H,e=extension(D,R,a)
                yield m,k,a,seed,np.linalg.matrix_rank(D),*e

@lru_cache(None)
def physical(n):
    return real_case(n,.64,.73)

def boundary():
    yield "sites T N sign true_velocity near_current boundary_error compression_error endpoint_bound raw_change".split()
    rng=np.random.default_rng(4991)
    for n in (3,4):
        W,x,D,A,sets=physical(n)
        vals,Q=np.linalg.eigh(A)
        for T in (1,2):
            b=vals/T
            for sg in (-1,1):
                V=dag(Q)@W(sg*T)@Q
                h=dag(Q)@x
                a=1.12
                J=herm(dag(V)@mul(b,b,V,a))
                Z=[herm(rnd(rng,len(x),len(x))) for _ in range(10)]
                for N in (1,2,4,9):
                    y=h.copy()
                    zsum=near=variation=0.
                    U=np.eye(len(h))
                    change=np.zeros_like(V)
                    for j in range(N):
                        c=Z[j]-dag(V)@Z[j+1]@V
                        change+=dag(U)@c@U
                        U=V@U
                        zsum+=np.vdot(y,(J+c)@y).real
                        near+=np.vdot(y,J@y).real
                        variation+=abs(np.vdot(y,c@y).real)
                        y=V@y
                    err=abs(zsum-near-np.vdot(h,Z[0]@h)+np.vdot(y,Z[N]@y))
                    op_err=norm(change-Z[0]+dag(U)@Z[N]@U)
                    endpoint=(op(Z[0])+op(Z[N]))/N
                    vel=(np.vdot(y,b*y)-np.vdot(h,b*h)).real/N
                    assert max(err,op_err)<1e-8 and abs(zsum-near)/N<=endpoint+1e-9
                    yield n,T,N,sg,vel,near/N,err,op_err,endpoint,variation/N

def coupled():
    yield "sites sign a s capture_error covariance_error extension_error correction_norm true_mixed corrected_mixed law_energy".split()
    n=3
    W,x,D,A,sets=physical(n)
    vals,Q=np.linalg.eigh(A)
    # Keep independent rows of each synthesis, without changing the effects.
    def columns(E):
        b,U=np.linalg.eigh(herm(dag(Q)@E@Q))
        keep=b>1.e-9
        return U[:,keep]*np.sqrt(b[keep])
    rows=[columns(S) for S in sets]
    for sg in (-1,1):
        V=dag(Q)@W(sg)@Q
        for a in (1.3,2.2,4.):
            J=herm(dag(V)@mul(vals,vals,V,a))
            for s in (0.,.35,1.):
                R=dag(Q)@W(-sg*s)@Q
                f=rows[0 if s==0 else (1 if s<1 else 2)]
                e=norm(f@dag(f)-dag(Q)@sets[0 if s==0 else (1 if s<1 else 2)]@Q)
                D0=R@f
                D1=V@D0
                D=np.column_stack([D0,D1])/np.sqrt(2)
                p=np.ones(D.shape[1])
                Z,errors=extension(D,mul(vals,p,D,a),a)
                C=J+Z-dag(V)@Z@V
                k=mul(vals,vals,V,a)
                r0=mul(vals,p[:f.shape[1]],D0,a)
                r1=mul(vals,p[:f.shape[1]],D1,a)
                predicted=(J-dag(V)@k)@D0+(Z@D0-r0)-dag(V)@(Z@D1-r1)+dag(V)@(k@D0+V@r0-r1)
                eq=norm(C@D0-predicted)
                y=dag(Q)@x
                assert max(e,eq)<2.e-8
                yield n,sg,a,s,e,eq,max(errors[:4]),op(Z),op(J@D0),op(C@D0),norm(dag(D0)@C@y)**2

def cells():
    yield "spin_sites n sign a first_probability gram_error cell_error capture_error stationarity observed_energy hidden_cost".split()
    for size in (6,9,16):
        if size==16:
            W,x,_,A,_=physical(2)
            b,Q=np.linalg.eigh(A)
            b=np.round(b,11)
            x=dag(Q)@x
            def step(t):
                return dag(Q)@W(t)@Q
        else:
            rng=np.random.default_rng(940+size)
            b=np.linspace(0.,12.,size)
            h=np.linspace(-1.91,2.08,size)
            Q=haar(rng,size)
            x=Q[:,1]
            def step(t):
                return (Q*np.exp(1j*h*t))@dag(Q)
        ids={m:np.where((m-2<=b)&(b<m+3))[0] for m in range(-5,19)}
        ids={m:f for m,f in ids.items() if len(f)}
        assert sum(len(f) for f in ids.values())==5*size
        for sign in (-1,1):
            V=step(sign)
            for a in (1.4,2.3):
                J=herm(dag(V)@mul(b,b,V,a))
                for pi in (.28,.5):
                    laws=[(0.,pi),(.625,1.-pi)]
                    law=[(u-s,t/2) for s,t in laws for u in [0.,1.]]
                    Dfull=[]
                    loc=[]
                    cell=cap=cost=0.
                    # Test sizes use a small distance threshold to activate the weights.
                    for s,t in laws:
                        blocks=[]
                        coeff=[]
                        for m,f in ids.items():
                            G=np.zeros((len(f),len(f)),complex)
                            w=np.where(m-b>=.6,np.minimum(a*a,np.maximum(0.,m-b))**6,0.)
                            for u in (0.,1.):
                                for r,z in law:
                                    B=step(sign*(u-s-r))[:,f]
                                    G+=z*(dag(B)@(w[:,None]*B))
                            lam,Y=np.linalg.eigh(herm(G))
                            assert lam.min()>-2.e-8
                            root=np.sqrt(1+lam)
                            R=(Y*(1./root))@dag(Y)
                            M=(Y*root)@dag(Y)
                            cell=max(cell,norm(R@(G+np.eye(len(f)))@R-np.eye(len(f))))
                            cost+=t*np.vdot(x[f],G@x[f]).real
                            blocks.append(np.eye(size)[:,f]@R)
                            coeff.append(M@x[f]/5.)
                        H=np.column_stack(blocks)
                        cap=max(cap,norm(H@np.concatenate(coeff)-x))
                        origin=step(-sign*s)@H
                        Dfull.extend([origin*np.sqrt(t/2),V@origin*np.sqrt(t/2)])
                        p=np.concatenate([np.full(len(f),m) for m,f in ids.items()])
                        loc.extend([p,p])
                    D=np.column_stack(Dfull)
                    p=np.concatenate(loc)
                    M=dag(D)@D
                    d=p[:,None]-p
                    hs=M*chi(d/(a*a))
                    ph=np.exp(1j*p/a)
                    ph0=np.exp(1j*b/a)
                    psi=ph0[:,None]*D*ph.conj()
                    gram=norm(dag(psi)@psi-ph[:,None]*M*ph.conj())+norm(hs-dag(hs))
                    Z,errs=extension(D,mul(b,p,D,a),a)
                    C=J+Z-dag(V)@Z@V
                    # The two appearances are consecutive copies of the same weighted column.
                    k=5*size
                    observed=sum(2*norm(dag(D[:,i*k:(i+1)*k])@C@x)**2 for i in (0,2))
                    y=V@x
                    stat=abs(np.vdot(x,(C-J)@x)-np.vdot(x,Z@x)+np.vdot(y,Z@y))
                    assert max(cell,cap,gram,stat)<2e-8
                    yield 2 if size==16 else 0,size,sign,a,pi,gram,cell,cap,stat,observed,cost

def emission():
    yield "a arms steps signed_mean corrected_norm telescope_ratio mixed_root boundary_error".split()
    for j in range(6,35):
        a=2.**j
        k=1+j//2
        b=np.r_[0.,np.sqrt(a)*2.**np.arange(k)]
        x=np.eye(k+1)[0]
        y=np.r_[0.,np.ones(k)/np.sqrt(k)]
        u=np.r_[0.,1./b[1:]]
        w=norm(u)
        u/=w
        def step(t):
            return (np.eye(k+1)+np.sin(w*t)*(np.outer(u,x)-np.outer(x,u))
                    -2*np.sin(w*t/2)**2*(np.outer(x,x)+np.outer(u,u)))
        V=step(1.)
        J=herm(V.T@mul(b,b,V,a))
        Z=np.diag(b)
        C=J+Z-V.T@Z@V
        # The comparison with huge diagonal entries is scaled by ||Z||.
        n=int(a**.25)
        vals=np.array([(step(t)@y)@J@(step(t)@x) for t in range(n)])
        ref=(step(n)@y)@(b*(step(n)@x))
        err=abs(vals.sum()-ref)
        assert max(norm(C)/a,err)<2e-9 and vals.min()>0
        yield a,k,n,vals.mean(),norm(C)/a,vals.sum()/ref,vals.min()/np.sqrt(k),err

def contrast():
    yield "a steps new_cost two_end_cost mean_absolute signed_mean endpoint_error".split()
    V=np.array([[0.,1.],[1.,0.]])
    p=np.diag([1.,0.])
    for a in [1.,2.,4.,16.,256.,4096.]:
        H=p+np.eye(2)/a**2
        B=np.linalg.inv(H)+V.T@np.linalg.inv(H)@V
        for N in (1,2,3,4,7,12,31,64):
            z=a*p
            x=np.array([1.,0.])
            vals=[]
            for _ in range(N):
                vals.append(x@(z-V.T@z@V)@x)
                assert max(x@p@x,(V@x)@p@(V@x))==1.
                x=V@x
            e=abs(sum(vals)-a+x@z@x)
            assert e<1.e-10 and abs(B[0,0]-a*a-1./(1.+a**-2))<1e-7
            yield a,N,1.,np.sqrt(B[0,0]),np.mean(abs(np.array(vals))),np.mean(vals),e

def prox():
    """Coordinate tests. With a >= sqrt(n) the synthesis norm is exactly l1."""
    yield "n rho seed scale relative_peak dual_gap norm_error cost_excess retained fraction".split()
    for n in (4,9,16,25,64):
        for rho in (1.1/np.sqrt(n),.63,.83):
            for seed in range(8):
                rng=np.random.default_rng(48050+n*10+seed)
                x=rnd(rng,n,1).ravel()
                scale=10.**(-2*seed)
                x[0]*=10.**seed
                x=x/norm(x)*scale
                mag=abs(x)
                lo,hi=0.,scale
                for _ in range(120):
                    t=(lo+hi)*.5
                    if t<=rho*norm(np.minimum(mag,t)):
                        lo=t
                    else:
                        hi=t
                z=x*np.minimum(1.,(lo+hi)*.5/mag)
                e=x-z
                peak=max(abs(z))/norm(z)
                cost=norm(z)+rho*sum(abs(e))
                gap=abs(cost-np.vdot(z/norm(z),x).real)/scale
                err=norm(x-e-z)/scale
                excess=max(0.,cost/scale-1.)
                assert max(0.,peak-rho,gap,err,excess)<2e-12 and norm(z)>0.
                yield n,rho,seed,scale,peak,gap,err,excess,norm(z),norm(z)/scale

def ordered():
    """Directional zero pattern with a different left reach at each price."""
    yield "n max_price a seed min_probability forbidden gram_error leakage shift_norm bound direct_error".split()
    for n in (10,21,32):
        for k in (2,3,4):
            for a in (16.,128.):
                for seed in range(6):
                    rng=np.random.default_rng(1441+seed+n)
                    w=2.**np.arange(k)
                    pr=np.geomspace(1.,10.**(-2*seed),k)
                    rng.shuffle(pr)
                    pr=pr/pr.sum()
                    m=np.repeat(np.arange(n),k)
                    cost=np.tile(w,n)
                    t=m-np.arange(n)[:,None]
                    D=rnd(rng,n,n*k)*((t>=0)&(t<=cost))
                    for i in range(k):
                        H=D[:,i::k]
                        H*=np.sqrt(pr[i])/(w[i]*op(H))
                    D+=rnd(rng,n,n*k)/a**6
                    gram=dag(D)@D
                    left=m[:,None]<m-cost
                    forbid=left|left.T
                    F=np.where(forbid,gram,0)
                    G=gram-F+np.eye(n*k)/a**2
                    # Columns are ordered by increasing m. The upper triangular
                    # Cholesky factor supplies the nested orthogonal increments.
                    E=dag(np.linalg.cholesky(G))
                    residual=norm(dag(E)@E-G)
                    leakage=norm(E[left|(m[:,None]>m)])
                    shift=(m[:,None]-m)*E
                    bound=0.
                    for i in range(k):
                        assert op(E[:,i::k])<=np.sqrt(pr[i])/w[i]+1./a+2e-10
                        bound+=op(shift[:,i::k])**2
                    angle=.012
                    direct=op(E*np.exp(-1j*angle*m)-np.exp(-1j*angle*m)[:,None]*E)
                    err=max(0.,direct-angle*op(shift))
                    assert max(residual,leakage,err)<1e-10
                    assert op(shift)**2<=bound+1.e-10
                    assert norm(F)<12/a**5 and op(gram-dag(E)@E)<2./a**2
                    yield n,max(w),a,seed,min(pr),norm(F),residual,leakage,op(shift),np.sqrt(bound),err

def interval():
    """Overlapping intervals ordered by right ends, with perturbed input."""
    yield "sites prices seed forbidden residual leakage shift_norm direct_error".split()
    for n in (8,12,19):
        for k in (2,3,4):
            for seed in range(4):
                rng=np.random.default_rng(94831+seed+n)
                m=np.repeat(np.arange(n),k)
                w=np.tile(2.**np.arange(k),n)
                left=m-w
                right=m+w
                slots=np.arange(-max(w),n+max(w))[:,None]
                D=rnd(rng,len(slots),len(m))*((slots>=left)&(slots<=right))/w
                D+=1.e-8*rnd(rng,len(slots),len(m))
                G=dag(D)@D
                kill=right[:,None]<left
                F=np.where(kill|kill.T,G,0.)
                G=G-F+1.e-5*np.eye(len(m))
                order=np.argsort(right,kind="stable")
                E=dag(np.linalg.cholesky(G[order,:][:,order]))[:,np.argsort(order)]
                out=right[order,None]
                err=norm(dag(E)@E-G)
                leakage=norm(E[(out<left)|(out>right)])
                shift=op((out-m)*E)
                t=.27
                direct=op(E*(np.exp(-1j*t*m)-np.exp(-1j*t*out)))
                gap=max(0.,direct-t*shift)
                assert max(err,leakage,gap)<1e-9 and op(F)<1e-6
                yield n,k,seed,norm(F),err,leakage,shift,gap

def spectral():
    """Integrate a compact cosine window piecewise and check the band tests."""
    yield "n Q seed quadrature autocorrelation inverse leakage phase_excess positive_part".split()
    zs,ws=np.polynomial.legendre.leggauss(14)
    for n in (4,7,10):
        for Q in (1.,3.,9.):
            for seed in range(4):
                rng=np.random.default_rng(4400+seed+n)
                freq=np.sort(rng.uniform(-1.5,1.5,n))
                f=freq*Q
                C=herm(rnd(rng,n,n))
                F=rnd(rng,n,n)
                x=haar(rng,n)[:,0]
                edges=np.unique(np.r_[f-1,f+1])
                m=np.zeros(n)
                total=np.zeros_like(C)
                err=leak=phase=positive=0.
                dist=abs(f[:,None]-f)
                ref=np.where(dist<=2,(1.-dist*.5)*np.cos(np.pi*.5*dist)
                                    +np.sin(np.pi*.5*dist)/np.pi,0.)
                for a,b in zip(edges,edges[1:]):
                    for z,weight in zip((a+b)*.5+zs*(b-a)*.5,ws*(b-a)*.5):
                        band=abs(f-z)<=1.
                        s=np.where(band,np.cos((f-z)*np.pi*.5),0.)
                        K=s[:,None]*C*s
                        m+=weight*s*s
                        total+=weight*K
                        d,U=np.linalg.eigh(K)
                        keep=d>=.11
                        P=U[:,keep]@dag(U[:,keep])
                        leak=max(leak,norm(P[~band]))
                        inv=(U[:,keep]/d[keep])@dag(U[:,keep])
                        err=max(err,norm(F@K@inv-F@P),.11*op(F@P)-op(F@K))
                        phase=max(phase,op((np.exp(1j*.37*(f-z))-1.)[:,None]*P)-.37)
                        mass=abs(dag(U)@x)**2
                        yy=np.r_[0.,d[d>0.]]
                        value=sum((r-l)*sum(mass[d>=r]) for l,r in zip(yy,yy[1:]))
                        positive=max(positive,abs(value-np.maximum(d,0)@mass))
                dif=[norm(m-1.),norm(total-ref*C),err,leak,phase,positive]
                assert max(dif)<2.e-10
                yield n,Q,seed,*dif

def odd():
    """Signed positive/negative pairing and smooth frequency differences."""
    yield "sites n T sign N shells pairing reversal diagonal shell_identity telescope sum_error low_ratio".split()
    for n in (6,9,16):
        if n==16:
            W,_,_,A,_=physical(2)
            h=np.real(-1j*(W(.0001)-W(-.0001))/.0002)
            # Recover exact generator from the short phase by inverse sine.
            d,Q=np.linalg.eigh(herm(h))
            f=np.arcsin(.0001*d)/.0001
            A=dag(Q)@A@Q
            assert norm(A.imag)<1e-10
            A=A.real
        else:
            f=np.round(np.linspace(-3,2,n),1)
            f[1]=f[0]
            f[-1]=f[-2]+1.e-7
            A=herm(rnd(np.random.default_rng(3354+n),n,n).real)
        rng=np.random.default_rng(n)
        x=rng.normal(size=n)
        x=x/norm(x)
        Z=herm(rnd(rng,n,n).real)
        Av=op(A)
        for T in (.13,.31):
            for sign in (-1,1):
                L=T*sign*f
                D=L[:,None]-L
                def shift(Q,u):
                    return Q*np.exp(-1j*u*D)
                B=A/T
                J=shift(B,1)-B
                C=J+Z-shift(Z,1)
                H=shift(C,-.5)
                lam,U=np.linalg.eigh(H)
                top=(U*np.maximum(lam,0.))@dag(U)
                rev=norm(H+H.conj())
                pair=norm(top-top.conj()-H)
                diag=norm(H[D==0.])
                for N in (1,3,11,61,256):
                    u=np.arange(N)+.5
                    g=-2j*np.mean(np.sin(D[:,:,None]*u),axis=2)
                    y=abs(D)*N
                    lo=int(np.floor(np.log2(min(y[y>0.]))))-3
                    hi=int(np.ceil(np.log2(max(y.flat))))+1
                    S=0.
                    count=0
                    err=ratio=0.
                    for k in range(lo,hi+1):
                        z=D*N/2.**k
                        psi=chi(z*.5)-chi(z)
                        if not np.any(psi):
                            continue
                        count+=1
                        raw=x@(psi*(shift(B,N)-B))@x/N
                        corr=x@(psi*(Z-shift(Z,N)))@x/N
                        odd_value=x@(g*psi*top)@x
                        err=max(err,abs(odd_value-raw-corr))
                        S+=odd_value
                        if -9<=k<=0:
                            ratio=max(ratio,abs(raw)*N*T/Av/4.**k)
                    target=x@(shift(B-Z,N)-(B-Z))@x/N
                    telesc=abs(x@(g*top)@x-target)
                    total=abs(S-target)
                    assert max(err,telesc,total,pair,rev,diag)<1.e-10
                    yield 2 if n==16 else 0,n,T,sign,N,count,pair,rev,diag,err,telesc,total,ratio

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    for f in (price,dilation,boundary,coupled,cells,emission,contrast,prox,ordered,interval,spectral,odd):
        store(f.__name__,f(),a.save)
