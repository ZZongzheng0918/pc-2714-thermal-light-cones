"""Small matrices and scalar diagnostics for note 55. No asymptotic inference."""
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

def mask(x,y,d):
    return (1-chi(x/d))*(1-chi(y/d))*(1-chi((x-y)/d))

def kernel(x,y,a,b,T,d):
    w=lambda u: weight(u,a)
    p=ph(a*x)*ph(a*y)
    g=p*mask(x,y,d)*m(x,y,b,w)
    denom=s(x,1/T).conj()*s(y,1/T)
    k=np.divide(g,denom,out=np.zeros_like(g),where=denom!=0)
    return g,k

def sample(seed,n):
    gen=np.random.default_rng(seed)
    def mat():
        z=gen.normal(size=(n,n))+1j*gen.normal(size=(n,n))
        return (z+dag(z))/(3*np.sqrt(n))
    A,B,E,F=mat(),mat(),mat(),mat()
    X=mat()[:,0]
    X=X/norm(X)
    q=gen.normal(size=n)
    q[2]=q[1]
    r=q[None,:]-q[:,None]
    return A,B,E,F,X,r

def pair(A,B,X,k):
    return np.einsum('ij,ik,ijk->',(A*X).conj(),B*X,k).real

def axes():
    yield 'a','b','delta','axis_error','swap_error','sine_error','hole_scaled'
    u=np.linspace(-5,5,92)
    for a in (.02,.07,.25,.5):
        w=lambda z: weight(z,a)
        for b in (a,.15*a,.01*a):
            for d in (.04,.02,.01,.005):
                zero=u*0
                tests=[(zero,u),(u,zero),(u,u)]
                e=max(check(m(x,y,b,w),zero) for x,y in tests)
                x=u[:,None]
                y=u[None,:]*1.24
                z=m(x,y,b,w)
                f=lambda x:s(x,b)*w(x)
                alt=s(2*x,b)*np.cos(b*(y-x)/2)*w(y-x)+(np.cos(b*x)-1)*f(y-x)+f(y-x)-f(y)+f(x)
                ax=max(np.max(abs(m(t,v,b,w)*(1-mask(t,v,d)))) for t,v in
                       [(zero+d,u),(u,zero+d),(u,u+d)])
                yield a,b,d,e,check(z,-m(y,x,b,w)),check(z,alt),ax/d

def phases():
    # Direct Gauss integration of a different odd time weight.
    yield 'seed','b','time','spectrum','error','without_centering'
    u,v=np.polynomial.legendre.leggauss(220)
    u=u*10
    v=v*10*u*np.exp(-u*u/2)
    w=lambda t:1j*np.sqrt(2*np.pi)*t*np.exp(-t*t/2)
    for seed in range(14):
        A,B,_,_,X,r=sample(70+seed,9)
        def y(t,A):
            return (np.exp(1j*t[:,None,None]*r)*A)@X
        for b in (.02,.1,.6):
            def test(center):
                def f(q):
                    l=y(u-q,A)-center*(A@X)
                    z=y(u+q,B)-center*(B@X)
                    return np.sum(l.conj()*z,axis=1).real
                return v@(f(b/2)-f(-b/2))/b
            z=test(1)
            x,y1=r[:,:,None],r[:,None,:]
            t=pair(A,B,X,m(x,y1,b,w))
            raw=pair(A,B,X,s(x+y1,b)*w(y1-x))
            yield seed,b,z,t,check(z,t),check(raw,test(0))

def frequency():
    yield 'seed','a','b','g_norm','k_norm','current_error','swap_error','support_error'
    for seed in range(24):
        A,B,_,_,X,r=sample(300+seed,12)
        for a in (.05,.2,.4):
            T=32
            x,y=r[:,:,None],r[:,None,:]
            for b in (a/3,a):
                g,k=kernel(x,y,a,b,T,.04)
                h=pair(A*s(r,1/T),B*s(r,1/T),X,k)
                bad=(abs(x)<=.04)|(abs(y)<=.04)|(abs(x-y)<=.04)|(abs(x)>2/a)|(abs(y)>2/a)
                yield seed,a,b,norm(g),norm(k),check(h,pair(A,B,X,g)),check(k,-k.swapaxes(1,2).conj()),check(g[bad],0)

def perturb():
    yield 'seed','v','exact','changed','expansion','linear_left','linear_right'
    for seed in range(36):
        A,B,E,F,X,r=sample(540+seed,10)
        T=23
        g,k=kernel(r[:,:,None],r[:,None,:],.15,.075,T,.04)
        z=s(r,1/T)
        for v in (1,4,11):
            L,R=A*z*v,B*z*v
            Y=lambda a,b:pair(a,b,X,k)
            exact=v*v*pair(A,B,X,g)
            changed=Y(L-E,R-F)
            d1=v*pair(E,B,X,k*z[:,None,:])
            d2=v*pair(A,F,X,k*z[:,:,None].conj())
            yield seed,v,exact,changed,check(exact-changed,d1+d2-Y(E,F)),check(d1,Y(E,R)),check(d2,Y(L,F))

def dyadic():
    yield 'a','b','j','l','weighted_kmax','kx','ky'
    for a in (.001,.01,.1):
        for b in (a/8,a):
            for j in range(9):
                for l in range(9):
                    r,t=2**j,2**l
                    q=np.linspace(.5,2,27)
                    x=r*np.r_[-q,q][:,None]
                    y=t*q[None,:]+.27
                    g,k=kernel(x,y,a,b,4000,.03)
                    check(g,s(x,1/4000).conj()*s(y,1/4000)*k)
                    cost=abs(k).max()*(max(r,t) if abs(j-l)<=3 else r*t)
                    assert cost<50
                    yield a,b,j,l,cost,abs(x*k).max(),abs(y*k).max()

def highrank():
    yield 'seed','dimension','index','tail','upper','quadratic_error','diagonal','cross'
    for seed in range(18):
        gen=np.random.default_rng(812+seed)
        n=6+seed
        cols=[]
        for j in range(10):
            b=gen.normal(size=(4+j,n))+1j*gen.normal(size=(4+j,n))
            b=b/np.linalg.norm(b,2)
            cols.append(2.**(-j)*(dag(b)@b))
        G=sum(cols)
        val=np.linalg.eigvalsh(G)
        z=(gen.random(n)>.22).astype(float)
        cross=2*np.sum(np.triu(G*z*z[:,None],1)).real
        di=np.diag(G).real@z
        for j in range(10):
            tail=np.trace(sum(cols[j:])).real
            ub=sum(np.minimum(2.**(1-j),val))
            assert tail<=ub+1e-9
            yield seed,n,j,tail,ub,check(di+cross,(z@G@z).real),di,cross

def spatial():
    yield 'n','h','cutL','cutR','time','lag','pair','right','actual_error','leak_norm','identity'
    for n in (4,5,6):
        for h in (.38,.94):
            X,w,U,P,_,_=model(n,h,.7)
            i,j=1,n-1
            for t in (0,.5,1,2,4):
                a=U(t,X)
                for lag in (-1,-.2,0,.2,1):
                    d=U(t+lag,X)
                    e=U(lag,P(i,a))
                    f=d-P(j,d)
                    z=inner(U(lag,a-P(i,a)),f)
                    right=inner(f,f)
                    leak=e-P(j,e)
                    assert abs(right-z)<=norm(leak)+1e-9
                    yield n,h,i,j,t,lag,z,right,abs(right-z),norm(leak),check(right-z,inner(leak,d))

def block():
    yield 'n','h','i','t','D','mass','full','kept','step_error','projection_error'
    for n in (4,5):
        for h in (.28,.91):
            X,w,U,P,_,_=model(n,h,.62)
            def B(x): return x-P(n-1,x)
            for t in (0,.3,1,2,4):
                a=U(t,X)
                for i in (1,2):
                    l=P(i,a)
                    y=a-l
                    for D in (.25,1,2):
                        def J(x): return U(-D,B(U(D,x)))-B(x)
                        full=inner(a,J(a))
                        z=inner(y,J(y))
                        cross=2*inner(y,J(l))+inner(l,J(l))
                        e=check(full,norm(B(U(D,a)))**2-norm(B(a))**2)
                        yield n,h,i,t,D,norm(y)**2,full,z,e,check(full-z,cross)

def clipping():
    yield 'seed','theta','D','kept','discarded','price','min_endpoint','parts_error'
    for seed in range(16):
        rng=np.random.default_rng(200+seed)
        u=np.linspace(-np.pi,np.pi,1024,endpoint=False)
        f=(1+np.cos(2*u+rng.uniform()))/2
        w=np.sin(3*u+.1)+np.cos(2*u)
        for D in (1,2,4):
            for theta in (.1,.2,.3):
                g=np.roll(f,-D)
                p=np.minimum(f,theta)
                dp=np.roll(p,-D)-p
                d=g-f
                frac=np.divide(d-dp,d,out=np.zeros_like(d),where=d!=0)
                assert frac.min()>-1e-8 and frac.max()<1+1e-8
                val=w@dp
                diff=np.roll(w,D)-w
                cost=theta*sum(abs(diff))
                minimum=np.minimum(f,g)[frac>1e-8].min()
                assert abs(val)<=cost+1e-9 and minimum>=theta/2
                yield seed,theta,D,w@(frac*d),val,cost,minimum,check(val,p@diff)

def clock():
    yield 'a','b','gap','mean_velocity','ordered','error'
    # A deterministic front gives an exact trajectory with a zero short-lag defect.
    for a in (.08,.04,.02):
        du=.0001
        u=np.arange(-160000,160000)*du
        for b in (a,.5*a,.1*a):
            def w0(t):
                from scipy.special import ndtr
                return ndtr(t/a)-ndtr(t)
            for gap in (.3,.55,.7):
                v=(abs(u+b/2)>gap).astype(float)
                r=(abs(u-b/2)>gap).astype(float)
                l1=(abs(u-b/2)>.15)
                l2=(abs(u+b/2)>.15)
                z=(w0(u)@(v-r))*du/b
                cyc=(w0(u)@(l1*v-l2*r))*du/b
                assert z>0
                yield a,b,gap,z,cyc,check(z,cyc)

def lags():
    yield 'n','d','D','s','t','backward','other_sign','error'
    for n in (6,7):
        X,w,U,P,A,R=model(n,.71,.57)
        def J(d,y):
            z=U(-.5,y)
            return U(.5,(R(d,z)+R(d,z,True))/2)
        for d in (1,2):
            for D in (1,2):
                for u,t in ((.3,.5),(1.3,-.8),(-2.,2.4)):
                    a=J(d,U(u,X))
                    b=J(D,U(t,X))
                    s0=inner(U(-u,a),U(-t,b))
                    back=inner(a,U(u-t,b))
                    yield n,d,D,u,t,back,inner(a,U(t-u,b)),check(back,s0)

def physical():
    yield 'n','h','T','left','right','matrix_error','power_error','signed'
    for n in (3,4):
        for h in (.35,.8):
            X,w,U,P,frame,_=setup(n,h,.6)
            _,bonds,field=chain(n,2.5,h)
            H=sum(bonds.values())+sum(field)
            e,A=np.linalg.eigh(H)
            basis=np.kron(A,A.conj())
            lev=(e[:,None]-e).ravel()
            v=dag(basis)@X.ravel()
            def q(i):
                z=dag(basis)@frame(i)
                return np.eye(len(z))-z@dag(z)
            l,r=q(1),q(n-1)
            for T in (.6,1.3,3.1):
                gap=T*(lev[None,:]-lev[:,None])
                a=.25
                # Accumulate one common output frequency coordinate at a time.
                val=res=0.
                for row in range(len(v)):
                    x=gap[row,:,None]
                    y=gap[row,None,:]
                    g,k=kernel(x,y,a,.15,T,.03)
                    u=l[row]*v
                    z=r[row]*v
                    j=s(gap[row],1/T)
                    val+=(u.conj()@g@z).real
                    res+=((j*u).conj()@k@(j*z)).real
                t=.41
                M=lambda u: (np.exp(1j*gap*t)*u)@v
                y=U(T*t,X)
                err=check(basis@M(r),U(-T*t,y-P(n-1,y)).ravel())
                yield n,h,T,norm(M(l)),norm(M(r)),err,check(val,res),val

def interlace():
    yield 'q','seed','error','smallest','max_off','sum_residual','survivors'
    for q in (2,4,8,16,32,64):
        for seed in range(10):
            rng=np.random.default_rng(1400+seed+q)
            f=.3+rng.random(4*q)
            i=np.arange(4*q)
            A=np.triu(np.broadcast_to(f,(4*q,4*q)),1)
            S=A-A.T
            L=np.eye(4*q)[::4]-np.eye(4*q)[2::4]
            R=np.eye(4*q)[1::4]-np.eye(4*q)[3::4]
            m=L@S@R.T
            diag=np.diag(f[1::4]+f[2::4])
            err=check(m,diag)
            p=rng.normal(size=(q,q))
            p=p*.6*q/(8*np.linalg.svd(p,compute_uv=False).sum())
            svals=np.linalg.svd(m+p,compute_uv=False)
            cnt=np.count_nonzero(svals>=.3)
            assert cnt>=q/2 and svals[q//4:].sum()>=.3*q/4
            yield q,seed,err,svals[-1],abs(m-diag).max(),sum(svals[q//4:]),cnt

def crossing():
    # Direct time quadrature. Point positions on an even outgoing trajectory.
    yield 'q','step','speed','diag_min','off_max','crossing_error','smallest'
    for q in (2,4,8,16,32):
        for step in (1,3,7):
            for speed in (.75,1.,1.4):
                dx=.6/(4*q)
                h=dx/12/speed
                u=(np.arange(-int(2/h),int(2/h))+.37)*h
                bounds=.2+np.arange(4*q)*dx
                w=u*np.exp(-u*u)
                def obs(z): return (speed*abs(z[:,None])>=bounds).astype(float)
                a,b=obs(u-h*step/2),obs(u+h*step/2)
                L=lambda x:x[:,::4]-x[:,2::4]
                R=lambda x:x[:,1::4]-x[:,3::4]
                y=(L(a).T@(w[:,None]*R(b))-L(b).T@(w[:,None]*R(a)))/step
                f=w@(b-a)/step
                diag=np.diag(f[1::4]+f[2::4])
                sv=np.linalg.svd(y,compute_uv=False)
                assert min(sv)>.1
                yield q,step,speed,min(np.diag(y)),np.max(abs(y-np.diag(np.diag(y)))),check(y,diag),sv[-1]

def nuclear():
    yield 'q','seed','nuclear','column_cost','slack','row_count'
    for q in (4,8,16,32,64):
        for seed in range(12):
            gen=np.random.default_rng(950+seed)
            def mat():
                A=gen.normal(size=(q+5,q))+1j*gen.normal(size=(q+5,q))
                return A/norm(A)
            W=gen.normal(size=12)+1j*gen.normal(size=12)
            W=W/sum(abs(W))
            A=np.zeros((q,q))
            cost=0.
            for z in W:
                B,C=mat(),mat()
                A+=(z*(dag(B)@C)).real
                cost+=abs(z)*norm(B)*norm(C)
            sv=np.linalg.svd(A,compute_uv=False)
            assert sv.sum()<=cost+1e-10
            yield q,seed,sv.sum(),cost,cost-sv.sum(),sum(sv>1e-12)

def sharp():
    # Scaled stress tests with two same-sign and two opposite-sign branches.
    yield 'q','Mpower','b','support_count','max_gap_ratio','scaled_max','wrong_sign'
    for q in (256,512,1024,2048,4096):
        for z in (1.4,2.,3.):
            a=1/(q*z)
            for b in (a,a/5):
                x=q*np.geomspace(.1,4*z,96)[:,None]
                x=np.concatenate((x,-x))
                y=x+np.linspace(-2*z*z,2*z*z,121)
                y=np.concatenate((y,-y),axis=1)
                g,k=kernel(x,y,a,b,q*100,.045)
                G=lambda t:(1-chi(t/(q*.11)))*chi(t/(q*z*z))
                maskg=G(x)*G(y)*chi((y-x)/(z*z))
                k=q*k*maskg
                active=abs(k)>1e-14
                assert active.any() and np.all((x*y)[active]>0)
                check(s(x,1/(q*100)).conj()*s(y,1/(q*100))*k,q*g*maskg,1e-6)
                yield q,z,b,active.sum(),(abs(y-x)/abs(x))[active].max(),abs(k).max(),sum((x*y)[active]<0)

def common():
    yield 'q','sample','cot_error','filter_error','phase_error','relative','comparison'
    rng=np.random.default_rng(461)
    for q in (64,128,256,512,1024,2048,4096):
        for trial in range(12):
            z=2.
            T=q*q*4.
            b=1/T
            x=rng.choice([-1.,1.])*q*rng.uniform(.3,1.5,40)
            y=x+rng.uniform(-1.,1.,40)
            u=rng.normal(size=len(x))+1j*rng.normal(size=len(x))
            v=rng.normal(size=len(y))+1j*rng.normal(size=len(y))
            t=rng.uniform(-2,2)
            a=1/(q*z)
            X=x[:,None]
            Y=y[None,:]
            f=lambda x: ph(a*x)*(1-chi(x/(.1*q)))*chi(x/(q*z*z))
            A=lambda x: f(x)*np.exp(1j*t*x)
            B=lambda x: -1j*q*A(x)/x
            v1=2*np.vdot(B(x)@u,A(y)@v)
            p=f(X)*f(Y)
            v2=u.conj()@(2j*q/X*p*np.exp(1j*t*(Y-X)))@v
            co=1j*q*b/2*(1/np.tan(b*X/2)+1/np.tan(b*Y/2))
            orig=q*s(X+Y,b)/(s(X,b).conj()*s(Y,b))
            cutoff=chi((Y-X)/(z*z))
            rem=orig-2j*q/X
            e=abs(cutoff*rem).max()
            assert e<200/q
            _,k=kernel(X,Y,a,b,T,.045)
            exact=q*k*cutoff
            approx=2j*q/X*p*weight(Y-X,a)*cutoff
            er=abs(exact-approx).max()
            assert er<800/q
            yield q,trial,check(orig,co),check(v1,v2),e,abs((X-Y)/X)[cutoff>0].max(),er

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    config=parser.parse_args()
    for table in (axes,phases,frequency,perturb,dyadic,highrank,spatial,block,clipping,clock,lags,physical,interlace,crossing,nuclear,sharp,common,):
        store(table.__name__,table(),config.save)
