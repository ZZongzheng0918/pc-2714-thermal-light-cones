"""Small finite tests for note 49. These do not extrapolate a propagation speed."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,gibbs,I,X,Y,Z,tensor
from gibbs import setup
from numpy.polynomial.legendre import leggauss
from scipy.linalg import solve_sylvester
from functools import lru_cache

def close(x,y=0,tol=3e-9):
    err=float(np.max(np.abs(x-y)))
    assert np.isfinite(err) and err<tol,err
    return err

def herm(x):
    return (x+dag(x))*.5

def positive(x):
    a,u=np.linalg.eigh(herm(x))
    return (u*np.maximum(0,a))@dag(u)

def models():
    for n in [2,3,4]:
        ops,b,h=chain(n,2.5,.69)
        for odd in [0,1]:
            H=sum(b.values())+sum(h)+odd*(.42*ops[0][1]@ops[1][2]+.37*ops[-1][1]+.2*ops[0][2])
            E,U=np.linalg.eigh(H)
            for beta in [.3,1.41]:
                p=np.exp(-beta*(E-E.min()))
                p/=sum(p)
                yield n,odd,beta,ops,E,U,p

def nested():
    yield "sites","complex","beta","cut","time","nest","normal","adjoint","split","trace_bound","fourth_bound"
    for n,odd,beta,ops,E,U,p in models():
        d=len(E)
        l=(E[:,None]-E).ravel()
        w=np.sqrt((p[:,None]+p)/2).ravel()
        R=np.kron(U,U.conj())
        def apply(B):
            return w*(dag(R)@B.ravel())
        def inv(v):
            return (R@(v/w)).reshape(d,d)
        def evo(t,B):
            return inv(np.exp(1j*l*t)*apply(B))
        def cut(k,right):
            m=2**(n-k if right else k)
            eye=np.eye(d//m)
            cols=[apply(np.kron(eye,x) if right else np.kron(x,eye))
                  for x in np.eye(m*m).reshape(m*m,m,m)]
            q=np.linalg.qr(np.array(cols).T)[0]
            return q@dag(q)
        G=(U*p)@dag(U)
        O=(U*np.sqrt(p))@dag(U)
        G4=(U*p**.25)@dag(U)
        B0=(ops[0][0]+ops[0][1])/np.sqrt(2)
        D0=ops[-1][2]
        P0=np.zeros((d*d,d*d))
        Q0=np.eye(d*d)
        for k in range(1,n):
            P=cut(k,False)
            Q=cut(k,True)
            ne=max(close(P@P0,P0),close(Q0@Q,Q),close(P@apply(B0),apply(B0)),close(Q@apply(D0),apply(D0)))
            P0,Q0=P,Q
            m,r=2**k,d//2**k
            partial=lambda a:np.trace(a.reshape(m,r,m,r),axis1=1,axis2=3)
            for t in [-1.35,.28,1.69,2.8]:
                B=evo(.43*t,B0)
                D=evo(-.57*t,D0)
                L=inv(P@apply(B))
                S=inv(Q@apply(D))
                a=solve_sylvester(partial(G),partial(G),partial(G@B+B@G))
                normal=close(np.kron(a,np.eye(r)),L)
                adj=max(close(L,dag(L)),close(S,dag(S)),close(L@S,S@L))
                e,f=norm((B-L)@O),norm((D-S)@O)
                close(e,norm(apply(B)-P@apply(B)))
                assert max(norm(L@O),norm(S@O))<1+1e-9
                Y0=B@D-D@B
                power=norm(G4@Y0@G4)**4
                split=close(power,norm(G4@(evo(t,B0)@D0-D0@evo(t,B0))@G4)**4)
                a0=2*(e+f)-norm(O@Y0@O,ord="nuc")
                a1=32*(e*e+f*f)-power
                assert min(a0,a1)>-1e-8
                yield n,odd,beta,k,t,ne,normal,adj,split,a0,a1

@lru_cache(None)
def nodes(N):
    return leggauss(N)

def quad(a,b,N=28):
    t,w=nodes(N)
    return (a+b)*.5+(b-a)*.5*t,(b-a)*.5*w

def phi(x,h):
    return np.maximum(1-(x/h)**2,0)**3

def corr(w,h):
    # Polynomial integration on the overlap, separately on either side of 1.
    a=np.maximum(-h,1-w-h)
    b=np.minimum(h,1-w+h)
    x,y=quad(a[...,None],b[...,None],10)
    return np.where(b>a,np.sum(y*phi(x,h)*phi(x+w[...,None]-1,h),axis=-1),0.)

def dilate():
    yield "dimension","h","time","fzero","R","D","R_error","D_error","sign_error"
    rng=np.random.default_rng(271449)
    for d in (4,6,9):
        l=rng.uniform(-2,2,d)
        l[1]=l[0]
        x=rng.normal(size=d)+1j*rng.normal(size=d)
        x/=norm(x)
        A=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        A=dag(A)@A/d
        if d!=6:
            Q=np.eye(d)-np.outer(x,x.conj())
            A=Q@A@Q
        f0=np.vdot(x,A@x).real
        delta=l[None,:]-l[:,None]
        mask=delta>0
        gaps=delta[mask]
        co=(np.outer(x.conj(),x)*A).real[mask]
        for h in (.19,.36):
            # Left sides of (9),(10) integrated directly on the s-axis.
            knots=np.unique(np.r_[(1-2*h)/gaps,1/gaps,(1+2*h)/gaps])
            ss,ww=quad(knots[:-1,None],knots[1:,None],36)
            s=ss.ravel()
            kernel=corr(s[:,None]*gaps,h)
            R=-(kernel@co)/s
            D=-(kernel@(co*gaps))
            # Right sides from the whole Gaussian matrix, including both signs.
            z0,k0=quad(1-2*h,1)
            z1,k1=quad(1,1+2*h)
            z=np.r_[z0,z1]
            k=np.r_[k0,k1]*corr(z,h)
            for t in (.17,.89,2.,6.1):
                w=ww.ravel()*(-np.expm1(-(t/s)**2))
                r,d0=w@R,w@D
                exp=np.exp(-(t*delta[None,:,:]/z[:,None,None])**2)
                G=np.einsum("i,kij,ij,j->k",x.conj(),exp,A,x).real-f0
                er=close(r,.5*(k/z)@G)
                ed=close(d0,.5*k@G)
                # Separate frequency translation quadrature checks the current sign.
                step=1.15
                knots=np.unique(np.r_[step*l-h,step*l+h,step*l-1-h,step*l-1+h])
                u,du=quad(knots[:-1,None],knots[1:,None],12)
                a=phi(step*l-u.ravel()[:,None],h)*x
                b=phi(step*l-u.ravel()[:,None]-1,h)*x
                J=1j*delta*A
                value=-du.ravel()@np.sum(a.conj()*(b@J.T),axis=1).imag
                sig=close(value,-corr(step*gaps,h)@(co*gaps))
                yield d,h,t,f0,r,d0,er,ed,sig

def spin(n,h,beta):
    raw,w,tau,proj,frame,ops=setup(n,h,beta)
    _,bonds,fields=chain(n,2.5,h)
    E,U=np.linalg.eigh(sum(bonds.values())+sum(fields))
    R=np.kron(U,U.conj())
    size=len(E)**2
    A=sum(np.eye(size)-frame(k)@dag(frame(k)) for k in range(1,n))
    x=dag(R)@raw.ravel()
    A=herm(dag(R)@A@R)
    l=(E[:,None]-E).ravel()
    J=1j*(l[None,:]-l[:,None])*A
    close(A.imag)
    close(J.real)
    close(A@(dag(R)@w.ravel()))
    close(x.real)
    return l,A,x,J

def tilted(x,l,u,s,h,z):
    y=s*l-u
    return (x*phi(y,h)*np.exp(z*np.clip(y-.5,-2.,2.)),
            x*phi(y-1,h)*np.exp(-z*np.clip(y-.5,-2.,2.)))

def packets():
    yield "sites","field","beta","scale","tilt","pairs","mass","domination","overlap","orth","slope","opposite"
    for n in [3,4]:
        for field,beta in [(.49,.28),(.82,1.23)]:
            l,A,x,J=spin(n,field,beta)
            for s in [1.21,3.4,6.07]:
                O=np.outer(x,x.conj())*np.exp(-s*np.abs(l[:,None]-l))
                close(np.trace(O),1)
                vals,U=np.linalg.eigh(O)
                keep=vals>1e-12
                C=dag(U[:,keep])/np.sqrt(vals[keep])[:,None]
                for z in [.0,.42,1.6]:
                    def pairs(offset):
                        k=int(s*max(abs(l))/3)+2
                        for i in range(-k,k+1):
                            u=3*i+offset
                            a,b=tilted(x,l,u,s,.43,z)
                            if min(norm(a),norm(b))>1e-6:
                                yield a,b,u
                    P=max((list(pairs(t)) for t in np.arange(0,3,.19)),key=len)
                    assert P
                    D=np.zeros_like(A)
                    vectors=[]
                    slope=opposite=overlap=0.
                    for a,b,u in P:
                        vectors.extend([a/norm(a),b/norm(b)])
                        plus,minus=a+1j*b,a-1j*b
                        D+=np.outer(plus,plus.conj())
                        contrast=-np.vdot(a,J@b).imag
                        opposite=max(opposite,close(np.vdot(plus,J@plus),2*contrast),
                                     close(np.vdot(minus,J@minus),-2*contrast))
                        def r(t):
                            e,g=tilted(x,l,u,s,.43,t)
                            return -np.vdot(e,A@g).real/s
                        eps=2e-5
                        slope=max(slope,close((r(z-eps)-r(z+eps))/(2*eps),contrast))
                        overlap+=abs(np.vdot(vectors[-1],x))**2+abs(np.vdot(vectors[-2],x))**2
                    P0=np.array(vectors)
                    orth=close(P0@dag(P0),np.eye(len(P0)))
                    assert overlap+1e-10>=np.trace(D).real
                    price=np.linalg.eigvalsh(C@D@dag(C))[-1]
                    assert np.linalg.eigvalsh((price+1e-7)*O-D)[0]>-1e-8
                    yield n,field,beta,s,z,len(P),np.trace(D).real,price,overlap,orth,slope,opposite

def center():
    yield "sites","field","step","threshold","odd","layer","response","average","clipping","phase","gap"
    for n in [2,3]:
        for field in [.54,.98]:
            l,A,x,J=spin(n,field,.8)
            rng=np.random.default_rng(1600+n)
            Z=herm(rng.normal(size=A.shape))/len(x)
            e,V=np.linalg.eigh(A)
            for T in [.21,.7,1.17]:
                shift=lambda t:np.exp(1j*l*t)
                u=shift(T)
                m=dag(V)@(u[:,None]*V)
                r=(e[:,None]-e)/T
                # An odd smooth multiplier and a real auxiliary correction.
                step=herm(u.conj()[:,None]*(V@(m*r*np.exp(-r*r/4))@dag(V)))
                C=step+Z-u.conj()[:,None]*Z*u
                G=shift(T/2)[:,None]*C*shift(-T/2)
                odd=max(close(G.real),close(G,dag(G)))
                h=.8
                knots=np.unique(np.r_[T*l-h,T*l+h])
                centers,weights=quad(knots[:-1,None],knots[1:,None],9)
                H=np.zeros_like(A)
                for z,w in zip(centers.ravel(),weights.ravel()):
                    q=phi(T*l-z,h)
                    H+=w*q[:,None]*G*q
                av=close(H,G*corr(T*(l[None,:]-l[:,None])+1,h))
                idx=np.argsort(np.abs(x))[-2:]
                a,b=np.eye(len(x))[idx]
                y=(a+1j*b)/np.sqrt(2)
                val,Q=np.linalg.eigh(G)
                for factor in [.13,.35,.8]:
                    delta=max(val)*factor
                    plus=positive(G-delta*np.eye(len(x)))
                    minus=positive(-G-delta*np.eye(len(x)))
                    clipped=plus-minus
                    layer=close(minus,plus.conj())
                    contrast=close(np.vdot(y,clipped@y),-2*np.vdot(a,plus@b).imag)
                    assert norm(clipped-G,2)<=delta+1e-9
                    pieces=np.unique(np.r_[delta,val[val>delta]])
                    P=np.zeros_like(A)
                    for lo,hi in zip(pieces,pieces[1:]):
                        keep=val>(lo+hi)/2
                        P+=(hi-lo)*(Q[:,keep]@dag(Q[:,keep]))
                    layer=max(layer,close(plus,P))
                    center0=l[idx].mean()
                    eps=max(abs(l[idx]-center0))
                    def pos(t):
                        v=shift(t)*y
                        return np.vdot(v,A@v).real
                    gap=abs((pos(T/2)-pos(-T/2))/T-np.vdot(y,J@y).real)
                    assert gap<=T*eps**2*norm(A,2)+1e-9
                    phase=abs(np.vdot(y,(shift(T/2)[:,None]*Z*shift(-T/2)-
                                        shift(-T/2)[:,None]*Z*shift(T/2))@y))
                    assert phase<=2*T*eps*norm(Z,2)+1e-9
                    yield n,field,T,delta,odd,layer,contrast,av,norm(G-clipped,2),phase,gap

def means():
    yield "dimension","count","trace","square","positive_margin","trace_margin","off_error","diagonal","cross"
    rng=np.random.default_rng(129)
    for n in [4,11,23]:
        l=np.sort(rng.uniform(-3,3,n))
        x=rng.normal(size=n)
        x/=norm(x)
        O=np.outer(x,x)*np.exp(-np.abs(l[:,None]-l))
        vals,W=np.linalg.eigh(O)
        R=(W*np.sqrt(vals))@dag(W)
        for N in [2,3,8,17]:
            for _ in range(4):
                common=herm(1j*rng.normal(size=(n,n)))
                mats=[herm(1j*rng.normal(size=(n,n)))+common for j in range(N)]
                H=sum(mats)/N
                gram=np.array([[np.trace(O@A@B).real for A in mats] for B in mats])
                cross=(np.sum(gram)-np.trace(gram))/N**2
                diagonal=np.trace(gram)/N**2
                K=R@H@R
                a,Q=np.linalg.eigh(K)
                D=R@Q[:,a>0]@dag(Q[:,a>0])@R
                assert np.linalg.eigvalsh(O-D).min()>-1e-9
                margin=norm(K,ord="nuc")-np.trace(D@H).real
                close(np.trace(D@H),-np.trace(D.conj()@H))
                square=np.trace(H@H@O).real
                err=close(cross+diagonal,square)
                cost=norm(K,ord="nuc")
                assert min(margin,square-cost**2)>-1e-9
                yield n,N,cost,square,margin,square-cost**2,err,diagonal,cross

def intervals():
    yield "sites","field","direction","step","level","variance","mean","pullback","invariant","stationary","transfer","residual_slack"
    for n in (2,3,4):
        for h in (.51,1.01):
            l,A,x,J=spin(n,h,.77)
            _,bonds,fields=chain(n,2.5,h)
            E,U=np.linalg.eigh(sum(bonds.values())+sum(fields))
            p=np.exp(-.77*(E-min(E)))
            omega=np.diag(np.sqrt(p/p.sum())).ravel()
            rng=np.random.default_rng(818)
            z=rng.normal(size=len(x))+1j*rng.normal(size=len(x))
            z/=norm(z)
            for sign in (-1,1):
                shift=lambda v:np.exp(1j*v*sign*l)
                for step in (.14,.73):
                    tstar=7.35*step
                    F=lambda t:shift(-t)*(A@(shift(t)*x))
                    data=np.array([F(j*step) for j in range(33)])
                    fine=np.diff(data,axis=0)/step
                    for k in (1,2,3,4,5):
                        m=2**k
                        coarse=fine.reshape(32//m,m,-1).mean(axis=1)
                        avg=np.repeat(coarse,m,axis=0)
                        var=close(norm(fine-avg)**2,norm(fine)**2-norm(avg)**2)
                        mean=close(coarse.mean(axis=0),(F(32*step)-F(0))/(32*step))
                        a=1.2*step
                        b=a+m*step
                        v0=shift(step)
                        raw=(v0.conj()[:,None]*A*v0-A)/step
                        start=shift(tstar)*x
                        pull=sum(shift(tstar-a-j*step)*(raw@(shift(a+j*step-tstar)*start))
                                 for j in range(m))/m
                        expected=shift(tstar)*(F(b)-F(a))/(m*step)
                        pb=close(pull,expected)
                        inv=close(omega@pull)
                        sta=close(raw@omega)
                        lam=np.vdot(z,A@z).real
                        res=sum(norm((A-lam*np.eye(len(l)))@(shift(t-tstar)*z))
                                for t in (a,b))/(b-a)-abs(np.vdot(z,pull))
                        assert res>=-1e-9
                        # A varying sequence of diagonal boundary operators.
                        Zs=rng.normal(size=(m+1,len(l)))
                        Zs=Zs/np.maximum(1,np.max(abs(Zs),axis=1))[:,None]
                        correction=sum(shift(tstar-a-j*step)*(
                            Zs[j]*(shift(a+j*step-tstar)*start)-
                            v0.conj()*Zs[j+1]*v0*(shift(a+j*step-tstar)*start))
                            for j in range(m))/m
                        tr=close(correction,(Zs[0]-Zs[-1])*start/m)
                        yield n,h,sign,step,k,var,mean,pb,inv,sta,tr,res

def fixed():
    yield "sites","field","beta","clip","width","stationary","later_rows","first_row","measured","tail_error"
    for n in [3,4,5]:
        for h in [.48,1.02]:
            for beta in [.34,1.12]:
                raw,O,tau,proj,frame,ops=setup(n,h,beta)
                later=0.
                for k in range(2,n):
                    projected=proj(k,O)
                    later=max(later,close(projected,proj(k-1,projected)))
                for threshold in [.23,.49,.8]:
                    for d in [1,n-1]:
                        M=sum(ops[j][2] for j in range(d))/d
                        E=np.diag((np.abs(np.diag(M))>threshold).astype(float))
                        row=tau(.23,E@tau(-.23,proj(d,O)))
                        stat=close(O,tau(2.7,O))
                        measure=np.trace(E@O@O).real
                        err=close(norm(row)**2,measure)
                        yield n,h,beta,threshold,d,stat,later,norm(row),measure,err

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    for f in (nested,dilate,packets,center,means,intervals,fixed):
        store(f.__name__,f(),args.save)
