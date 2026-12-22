"""Small matrices and scalar diagnostics for note 56. No asymptotic inference."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs
from gibbs import spinmaps,setup
from functools import lru_cache

def inner(x,y):
    return float(np.vdot(x,y).real)

def check(x,y,tol=6e-9):
    err=float(np.max(np.abs(x-y)))
    assert np.isfinite(err) and err<tol,err
    return err

def grids(n,d,q):
    # n actual cuts, n+1 elementary increments
    out=[]
    for j in range(n+1):
        if j==0 or (j+q)//d!=(j+q-1)//d: out.append([j,j+1])
        else: out[-1][1]=j+1
    return out

@lru_cache(maxsize=4)
def model(N,h,beta):
    X,w,U,P,ops=spinmaps(N,h,beta)
    n=N-1
    def delta(L,y): return P(L[1],y)-P(L[0],y)
    def A(y): return n*y-sum(P(k,y) for k in range(1,n+1))
    def C(d,sign,x,adj=False,mode='inside'):
        out=np.zeros_like(x)
        for q in range(d):
            grid=grids(n,d,q)
            for m,c in ([(1,1)] if mode=='adjacent' else [(2,2),(3,1)]):
                for i in range(len(grid)-m):
                    a,b=grid[i],grid[i+m]
                    if mode=='inside' and b[1]>n: continue
                    if mode=='end' and b[1]<=n: continue
                    if adj:
                        out+=c*delta(a,U(-sign,delta(b,x)))
                    else:
                        out+=c*delta(b,U(sign,delta(a,x)))
        return out
    def R(d,x,adj=False,mode='inside'):
        if adj:
            return C(d,1,U(1,x),True,mode)-U(-1,C(d,-1,x,True,mode))
        return U(-1,C(d,1,x,False,mode))-C(d,-1,U(1,x),False,mode)
    return X,w,U,P,A,R



def s(x,b):
    return 2j*np.sin(.5*b*x)/b

def chi(x):
    t=np.clip(np.abs(x)-1,0,1)
    return 1-t*t*t*(10+t*(-15+6*t))

# A compact cubic spline in frequency. The corresponding density is a
# normalized fourth power of a sinc. Only used for finite identities.
def ph(x):
    t=np.abs(x)
    return (np.maximum(2-t,0)**3-4*np.maximum(1-t,0)**3)/4

def weight(x,a):
    return (ph(a*x)-ph(x))*(1-chi(x/.12))/(-1j*np.where(x==0,1,x))

def m(x,y,b,w):
    return s(x+y,b)*w(y-x)-s(y,b)*w(y)+s(x,b)*w(x)

def randmat(r,n,m):
    return (r.normal(size=(n,m))+1j*r.normal(size=(n,m)))/np.sqrt(n*m)

def nuclear(a):
    return np.linalg.svd(a,compute_uv=False).sum()

def phases():
    yield 'q','trial','derivative','exchange','symmetric_norm','directed_norm'
    r=np.random.default_rng(29603)
    for q in [4,9,18]:
        for trial in range(28):
            x=r.uniform(1,3,11)*q*r.choice([-1,1],11)
            a=1/(3*q)
            f=ph(a*x)*(1-chi(x/(.3*q)))
            D,E=(randmat(r,len(x),q) for _ in range(2))
            A=lambda t:f*np.exp(1j*x*t)
            B=lambda t:-1j*q*A(t)/x
            t=r.uniform(-1,1)
            dt=1e-7/q
            err=check((B(t+dt)-B(t-dt))/(2*dt*q),A(t),8e-8)
            z=x[None,:]-x[:,None]
            w=weight(z,a)*chi(z/(q**.45))
            def pair(L,R,w):
                return 2*(dag(L)@w@R).real
            BD=B(0)[:,None]*D
            BE=B(0)[:,None]*E
            M=pair(BD,A(0)[:,None]*E,w)
            Mt=pair(BE,A(0)[:,None]*D,w)
            s1=M+Mt.T
            s2=-pair(BD,BE,-1j*z*w)/q
            yield q,trial,err,check(s1,s2),nuclear(s1),nuclear(M)

def frequencies():
    yield 'q','v','trial','wrong_sign','kernel','linear','relative_gap','sinc_error'
    r=np.random.default_rng(1789)
    for q in [96,256,1024]:
        for v in (2.,3.,4.):
            for trial in range(15):
                x=q*r.uniform(1/v,3,41)*r.choice([-1,1],41)
                y=x+r.uniform(-3,3,len(x))
                z=y-x
                T=q**2/v
                a=1/(3*q)
                p=lambda w:ph(a*w)*(1-chi(w*v/q))*chi(w/(4*q))
                we=weight(z,a)*chi(z/2)
                k=2j/x*s(x,1/T).conj()*s(y,1/T)*we*p(x)*p(y)
                k2=2j*y*np.sinc(x/(2*np.pi*T))*np.sinc(y/(2*np.pi*T))*we*p(x)*p(y)
                false=np.sum((k!=0)&(x*y<=0))
                assert false==0
                yield q,v,trial,false,check(k,k2),check(2j*y-1j*(x+y),1j*z),max(abs(z/x)),max(abs(k-2j*y*we*p(x)*p(y)))

def tails():
    yield 'q','trial','rank','error_trace','tail_difference','best_rank'
    r=np.random.default_rng(3385)
    for q in (4,12,24):
        for trial in range(24):
            diag=r.normal(size=q)
            E=randmat(r,q,q).real
            M=E+np.diag(diag)
            U,s,V=np.linalg.svd(M,full_matrices=False)
            for k in (0,q//4,q//2,q-1,q):
                rest=M-(U[:,:k]*s[:k])@V[:k]
                delta=abs(s[k:].sum()-np.sort(abs(diag))[::-1][k:].sum())
                assert delta<=nuclear(E)+1e-9
                yield q,trial,k,nuclear(E),delta,check(nuclear(rest),s[k:].sum())

def spatial():
    yield 'q','trial','diagonal','offdiag','min_entry'
    rng=np.random.default_rng(780)
    for q in (3,8,15):
        for trial in range(24):
            a=rng.uniform(.02,2,size=4*q)
            x=np.arange(4*q)
            full=np.sign(x[None,:]-x[:,None])*a[np.maximum.outer(x,x)]
            eye=np.eye(4*q)
            C=(eye[::4]-eye[2::4])@full@(eye[1::4]-eye[3::4]).T
            e=check(C,np.diag(a[1::4]+a[2::4]))
            yield q,trial,e,nuclear(C-np.diag(np.diag(C))),np.min(C.diagonal())

def positive(a,fun):
    x,U=np.linalg.eigh((a+dag(a))/2)
    assert min(x)>0
    return (U*fun(x))@dag(U)

def S(a):
    x=np.linalg.eigvalsh(a)
    x=x[x>1e-14]
    return -np.sum(x*np.log(x))

def D(a,b):
    ans=-S(a)-inner(a,positive(b,np.log))
    assert ans>-1e-8
    return ans

def row(Y,n,c):
    return Y.reshape(2**c,2**(n-c),2**n).transpose(1,0,2).reshape(2**(n-c),-1)

def density(Y,n,c):
    r=row(Y,n,c)
    return r@dag(r)/norm(Y)**2

def ref(n,h,beta):
    _,bs,fs=chain(n,2.5,h)
    w=gibbs(sum(bs.values())+sum(fs),beta)
    return w@dag(w)

def lognorm(rows,g,z):
    k=1/(.5-z)
    w=positive(g,lambda x:x**(-z))
    return np.log(sum(np.sum(np.linalg.svd(w@A,compute_uv=False)**k) for A in rows))/k

def derivative(rows,g):
    e=1e-5
    return (lognorm(rows,g,e)-lognorm(rows,g,-e))/(2*e)

def completion():
    yield 'dim','blocks','trial','mass','derivative','entropy','mixing','slack'
    r=np.random.default_rng(9005)
    for n in (2,4,7):
        for m in (1,3,6):
            for trial in range(14):
                A=randmat(r,n,n+1)
                A/=norm(A)
                g=randmat(r,n,n+2)
                g=g@dag(g)
                g/=np.trace(g)
                B=[randmat(r,n,n) for _ in range(m)]
                T=sum(dag(w)@w for w in B)
                c=2*np.sqrt(np.max(np.linalg.eigvalsh(T)))
                B=[w/c for w in B]+[positive(np.eye(n)-T/c**2,np.sqrt)]
                rows=[w@A for w in B]
                masses=np.array([norm(w)**2 for w in rows])
                ent=sum(p*D(w@dag(w)/p,g) for p,w in zip(masses,rows))
                mix=-masses@np.log(masses)
                assert mix<=np.log(m+1)+1e-9
                yield n,m,trial,check(masses.sum(),1.),check(derivative(rows,g),ent-mix,2e-7),ent,mix,np.log(m+1)-mix

def conditional():
    yield 'sites','time','cut','edge','orientation','mass','suffix','strip','split_error','derivative'
    for n in (4,5):
        h,beta=.57,.64
        X,w,U,P,ops=spinmaps(n,h,beta)
        for t in (-1.2,-.6,.4,1.7):
            W=U(t,X)
            for c,b in ((0,1),(0,2),(1,2),(1,n-1)):
                Y=P(b,W-P(1,W)) if b>1 else P(b,W)
                for j,A in enumerate([Y,dag(Y)]):
                    p=norm(A)**2
                    a=density(A,n,c)
                    z=density(A,n,b)
                    g=ref(n-c,h,beta)
                    gr=ref(n-b,h,beta)
                    gl=ref(b-c,h,beta)
                    v=D(a,g)
                    w2=D(z,gr)
                    strip=-S(a)+S(z)-inner(a,np.kron(positive(gl,np.log),np.eye(len(z))))
                    # Exact correction when the isolated suffix reference is split.
                    corr=inner(a,positive(g,np.log)-positive(np.kron(gl,gr),np.log))
                    err=check(strip-v+w2,corr,3e-8)
                    assert strip>=-1e-8
                    yield n,t,c,b,j,p,v,strip,err,check(derivative([row(A,n,c)],g),v,1e-7)

def endpoints():
    yield 'sites','gap','sign','time','adjoint','reverse_slack','forward','reverse'
    for n in (4,5):
        X,w,U,P,ops=spinmaps(n,.66,.45)
        for d in range(1,n-1):
            b=d+1
            for sign in (-1,1):
                def V(y):
                    z=U(sign,P(1,y))
                    return d*(z-P(b,z))
                def adj(y): return d*P(1,U(-sign,y-P(b,y)))
                for t in (-2.,-.7,.33,1.23,2.14):
                    y=U(t,X)
                    z=U(-t/3,ops[-1][-1]@w)
                    vz=adj(z)
                    slack=norm(z)**2*norm(V(vz))**2-norm(vz)**4
                    assert slack>=-1e-9
                    yield n,d,sign,t,check(np.vdot(z,V(y)),np.vdot(vz,y)),slack,norm(V(y)),norm(vz)

def pairs():
    yield 'sites','time','width','raw_center','target_error','screened','untrimmed'
    for n in (4,5):
        X,w,U,P,A,R=model(n,.66,.56)
        for t in (-1.9,-.8,-.1,.25,.85,1.9):
            W=U(t,X)
            for d in (1,2):
                a=U(-.5,W)
                exact=inner(a,R(d,a))
                total=0.
                screened=0.
                err=0.
                for th in range(d):
                    grid=grids(n-1,d,th)
                    for sign in (-1,1):
                        L=U(-sign/2,W)
                        J=U(sign/2,W)
                        for m,c in [(2,2),(3,1)]:
                            for k in range(len(grid)-m):
                                l,h=grid[k]
                                b,e=grid[k+m]
                                if e>n-1: continue
                                a0=P(h,L)-P(l,L)
                                s0=P(h,L-P(l,L))
                                z=P(e,J-P(b,J))
                                z0=P(e,J)-P(b,J)
                                total+=c*sign*inner(z0,U(sign,a0))
                                V=U(sign,s0)
                                screened+=c*sign*inner(z,V-P(b,V))
                                defect=P(b,J-P(e,J))+P(b,J)-P(e,P(b,J))-P(b,P(b,J)-P(e,P(b,J)))
                                err=max(err,check(z-P(b,z)-z0,defect))
                yield n,t,d,check(exact,total),err,screened,total

def clocks():
    yield 'sites','T','cut','even','positive_integral','convolution','error'
    x,wg=np.polynomial.legendre.leggauss(32)
    x=(x+1)/2
    wg=wg/2
    for n in (3,4):
        X,w,U,P,ops=spinmaps(n,.71,.4)
        for T in (1.,2.,3.6):
            for j in range(1,n):
                # Integrate (1-t)[f(t+1/(2T))-f(t-1/(2T))] directly,
                # then compare against the boundary and interval averages.
                def f(t):
                    a=U(t*T,X)
                    return inner(a,a-P(j,a))
                b=1/T
                def avg(fun): return sum(v*fun(t) for t,v in zip(x,wg))
                direct=avg(lambda t:(1-t)*(f(t+b/2)-f(t-b/2)))
                # Integral of the box average using the exact trapezoid density.
                integral=b*avg(lambda t:t*f(b*(t-.5)))+(1-b)*avg(lambda t:f(b/2+(1-b)*t))
                integral+=b*avg(lambda t:t*f(1+b*(.5-t)))
                value=b*(integral-avg(lambda t:f(b*(t-.5))))
                yield n,T,j,check(f(.732),f(-.732)),direct,value,check(direct,value)

def position():
    yield 'sites','time','cut','probability','mean','comparison','complement'
    n=3
    X,w,U,P,ops=spinmaps(n,.51,.71)
    eye=np.eye(X.size)
    A=np.zeros_like(eye,dtype=complex)
    for i,e in enumerate(eye):
        v=e.reshape(X.shape)
        A[:,i]=sum(v-P(k,v) for k in range(1,n)).ravel()
    check(A,dag(A))
    vals,B=np.linalg.eigh(A)
    for t in np.linspace(-2,2,17):
        W=U(t,X)
        v=W.ravel()
        a=dag(B)@v
        p=abs(a)**2
        mean=p@vals
        obs=sum(norm(W-P(k,W))**2 for k in range(1,n))
        for j in (.5,1.,1.5):
            mask=vals<=j
            y=B[:,mask]@a[mask]
            yield n,t,j,p[mask].sum(),mean,check(mean,obs),check(norm(y)**2+norm(v-y)**2,1.)

def lagged():
    yield 'sites','cut','time','lag','decomposition','return_error','observed_mass'
    for n in (4,5):
        X,w,U,P,ops=spinmaps(n,.5,.82)
        for j in (1,2):
            for t in [-1.,-.45,.34,1.]:
                W=U(t,X)
                for lag in (-1.,-.31,0.,.41,.94):
                    v=U(lag,W)
                    a=P(j,v)
                    b=v-a
                    z=P(j+1,b)
                    external=a+b-P(j+1,b)
                    y=U(-lag,z)
                    err=check(W-y,U(-lag,external))
                    yield n,j,t,lag,err,norm(W-y),norm(z)**2

def windows():
    yield 'logd','index','log_ratio','log_moving_cost','log_cubic_cost','log_speed_cost','cap_active'
    # Logarithms allow widths well beyond the size of a finite spin simulation.
    for u in (140.,200.,300.,500.,800.,1200.):
        l=np.log(1+u)
        for j in range(2000):
            a=8*l+j*np.log(2.)
            if a>u/2: break
            lr=min(a+14*l,u/3-4*l)
            H=min(u+7*a/8-6*l,4*u/3-16*l)
            moving=H-lr-u+12*l
            cubic=3*lr-u+12*l
            speed=H-u-a+lr/16
            assert max(moving,cubic,speed)<1e-9
            yield u,j,a,moving,cubic,speed,float(H==4*u/3-16*l)

def centers():
    yield 'trial','ratio','offset','margin','mass','overlap'
    rng=np.random.default_rng(304)
    for j in range(9):
        F=4<<j
        for trial in range(24):
            y=int(rng.integers(-4000,4000))
            a=(y//4)*4
            x=a+rng.uniform(-64,64)
            u=y//F*F
            z=np.floor(x)
            R=int(rng.integers(F,2*F+1))
            r=abs(z-u)
            margin=u-3*F-(z-64*R)
            assert r<=40*F and margin>=21*F
            assert x-F>=u-100*F and x+F<=u+100*F
            centers=F*np.arange(-300,301)
            p=rng.random(300)
            p/=p.sum()
            atoms=F*rng.uniform(-180,180,len(p))
            cover=(abs(atoms[None,:]-centers[:,None])<=100*F)
            wt=(cover@p).sum()
            assert wt<=201+1e-9
            yield trial,F/4,r,margin,wt,cover.sum(axis=0).max()

def multiplicity():
    yield 'cells','widths','trial','moment','bound','fraction','gap'
    rng=np.random.default_rng(384)
    for n in (64,128,256):
        for M in (6,12,20):
            for trial in range(20):
                p=rng.random(n)
                p/=p.sum()
                masks=rng.random((M,n))<rng.uniform(.1,.8)
                k=masks.sum(axis=0)
                m=k@p
                check(m,(masks@p).sum())
                b=p[k>=m*.5].sum()
                assert b>=m/(2*M)-1e-10
                yield n,M,trial,m,m/(2*M),b,b-m/(2*M)

def conditional_min():
    yield 'bins','width','trial','energy','error','bound','mass_cap','fixed_lag','free_lag'
    rng=np.random.default_rng(7788)
    for F in [1,2,4,8,16]:
        for k in range(36):
            n=20
            # A finite array model of the last minimization, including variable errors.
            p=rng.uniform(0,1,(n,F))
            p/=p.sum()
            data=rng.uniform(0,1,(n,F,8))
            thermal=data**2/(F*n)
            pos=np.repeat(p.sum(axis=1)[:,None],F,axis=1)
            e=rng.uniform(0,.04/n,n)
            err=np.maximum(0,e[:,None,None]-thermal)
            r=np.maximum(0,e[:,None]-pos)
            m=np.minimum(pos,thermal.min(axis=2))
            worst=err.max(axis=(1,2)).sum()+r.max(axis=1).sum()
            fixed=np.minimum(pos[:,:,None],thermal).sum(axis=(0,1)).min()/F
            bound=m.sum()/F
            assert e.sum()<=bound+worst+1e-12
            assert bound<=min(fixed,1.)+1e-12
            yield n,F,k,e.sum(),worst,bound,pos.sum()/F,fixed,bound

def magnetic():
    yield 'sites','width','time','sign','rotation','mass','left','right','absolute_cap','phase'
    for n in [4,5]:
        X,w,U,P,ops=spinmaps(n,.7,.45)
        for d in range(1,n-2):
            h=2
            b=h+d
            for t in [.3,.9,1.5]:
                W=U(t,X)
                for sign in [-1,1]:
                    A=U(-sign/2,W)
                    source=P(h,A-P(h-1,A))
                    R=U(sign,source)
                    for u in [-.7,0,.32,1.]:
                        left=right=cap=err=0.
                        for y in range(b,n):
                            coeff=[(y-i)**(-2.5) for i in range(h)]
                            S=sum(coeff[i]*ops[i][2] for i in range(h))
                            Z=U(u,S)
                            left+=norm(Z@R)**2
                            right+=norm(R@Z)**2
                            cap+=sum(coeff)**2*norm(source)**2
                            err=max(err,check(norm(Z@R),norm(S@U(sign-u,source))),
                                    check(norm(R@Z),norm(U(sign-u,source)@S)))
                        assert max(left,right)<=cap+1e-10
                        yield n,d,t,sign,u,norm(source)**2,d*d*left,d*d*right,d*d*cap,err

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    config=parser.parse_args()
    for table in (phases,frequencies,tails,spatial,completion,conditional,endpoints,pairs,clocks,position,lagged,windows,centers,multiplicity,conditional_min,magnetic,):
        store(table.__name__,table(),config.save)
