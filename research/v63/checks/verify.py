"""Independent small-system diagnostics for note 63."""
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




def mass(v):
    return np.vdot(v,v).real
def entropy(v,H,beta):
    p=mass(v)
    if p<1.e-26:
        return 0.
    rho=v@dag(v)/p
    r=dag(v)@v/p
    e=np.linalg.eigvalsh(H)
    lz=np.log(np.exp(-beta*e).sum())
    s=np.linalg.svd(v,compute_uv=False)**2/p
    s=s[s>0]
    return p*(2*(lz+s@np.log(s))+beta*np.trace((rho+r)@H).real)
def cut(v,P):
    a=(P@v.ravel()).reshape(v.shape)
    return a,v-a
def gain(v,P,H,beta):
    return sum(entropy(a,H,beta) for a in cut(v,P))-entropy(v,H,beta)
def exactsign(u,t):
    C=np.cos(2*t)*np.cos(2*2**-2.5*t)
    a=1+C*C-2*C*np.cos(2*t*(1+np.array([-1,1])*2**-2.5))
    def D(e):
        p=np.mean(e)
        return 2*np.mean(e*np.log(np.maximum(e/p,1e-100)))/(1+u)**2
    return D((u+C*np.array([1.,-1.]))**2)+D(a)-D((u+np.array([1.,-1.]))**2)
def signs():
    yield ["field","beta","admixture","gain_pi8","gain_pi4","grid_error","gibbs_error","mass_error"]
    u=.03
    for h in [0.,.002,.02,.1,.3,.6]:
        ops,J,F=chain(3,2.5,h)
        H=sum(J.values())+sum(F)
        for beta in [0.,.005,.05,.2,.6]:
            O=gibbs(H,beta)
            cuts=[]
            for steps in [10,30]:
                Q,er=projection(3,J,F,[0],beta,steps)
                cuts.append(Q@dag(Q))
            g=[]
            for t in (np.pi/8,np.pi/4):
                U=unitary(H,t)
                B=(ops[0][0]+u*np.eye(8))/(1+u)
                v=U@B@dag(U)@O
                g.append([gain(v,P,H,beta) for P in cuts])
                if h==beta==0.:
                    assert abs(g[-1][-1]-exactsign(u,t))<1.e-10
            a,b=[row[-1] for row in g]
            err=np.max(np.abs(np.diff(np.array(g),axis=1)))
            if h<=.002 and beta<=.005:
                assert a>1.e-5 and b< -1.e-5
            assert err<1.e-7
            yield [h,beta,u,a,b,err,er,abs(mass(v)-mass(B@O))]

def one_chain(n,h,beta):
    ops,J,F=chain(n,2.5,h)
    H=sum(J.values())+sum(F)
    O=gibbs(H,beta)
    P={0:np.zeros((4**n,4**n)),n:np.eye(4**n)}
    for i in range(1,n):
        Q,_=projection(n,J,F,range(i),beta)
        P[i]=Q@dag(Q)
        assert norm(P[i]@O.ravel()-O.ravel())<1e-7
    return H,O,P,ops

def history():
    yield ["h","beta","translation","time","input","initial_cost","terminal_cost","gain_change","absolute_change","telescope_error","drift_error","mass_error"]
    n=4
    for h,beta in [(.08,.05),(.37,.48),(1.3,.84)]:
        H,O,P,ops=one_chain(n,h,beta)
        for q in range(n):
            for k,B in enumerate([ops[0][0],(ops[0][2]+np.eye(16))/2]):
                init=B@O
                c0=entropy(init,H,beta)
                for t in (0.,.05,.7,2.,13.,200.):
                    u=unitary(H,t)
                    V=u@init@dag(u)
                    gains={}
                    levels={}
                    def split(v,l,r,b):
                        levels.setdefault(2*b,[]).append(v)
                        if b==.5:
                            return
                        i=((l+q)//b+1)*b-q
                        if i>=r:
                            split(v,l,r,b/2)
                        else:
                            i=int(i)
                            gains[b,i]=gain(v,P[i],H,beta)
                            y,z=cut(v,P[i])
                            split(y,l,i,b/2)
                            split(z,i,r,b/2)
                    split(V,0,n,n)
                    cost={l:sum(entropy(y,H,beta) for y in ys) for l,ys in levels.items()}
                    if t==0.:
                        oldg=gains.copy()
                        oldc=cost.copy()
                    err=masserr=dev=0.
                    for l,ys in levels.items():
                        err=max(err,abs(cost[l]-c0-sum(g for (b,i),g in gains.items() if b>=l)))
                        masserr=max(masserr,abs(sum(mass(y) for y in ys)-mass(V)))
                        dev=max(dev,abs(cost[l]-oldc[l]-sum(g-oldg[b,i] for (b,i),g in gains.items() if b>=l)))
                    ch=cost[1]-oldc[1]
                    tv=sum(abs(g-oldg[b,i]) for (b,i),g in gains.items())
                    assert max(err,dev,masserr)<1.e-9 and abs(ch)<=tv+1.e-9
                    yield [h,beta,q,t,k,c0,cost[1],ch,tv,err,dev,masserr]

def spower(v,z):
    a,s,b=np.linalg.svd(v,full_matrices=False)
    w=np.zeros_like(s,dtype=complex)
    w[s>1.e-12]=s[s>1.e-12]**z
    return (a*w)@b
def K(v,loggamma):
    a,s,b=np.linalg.svd(v,full_matrices=False)
    return (a*(s*2*np.log(np.maximum(s,1.e-100))))@b-loggamma@v

def derivative():
    yield ["beta","lag","direction","derivative_error","dual_error","imaginary_lipschitz_ratio","input_gap","test_gap"]
    rng=np.random.default_rng(8533)
    for beta in [.09,.8,2.]:
        H,O,P,ops=one_chain(3,.58,beta)
        e,U=np.linalg.eigh(H)
        l=-beta*e-np.log(sum(np.exp(-beta*e)))
        loggamma=(U*l)@dag(U)
        def gp(z):
            return (U*np.exp(z*l))@dag(U)
        for s in [.0001,.1,1.,3.,16.]:
            W=unitary(H,s)
            op=np.kron(W,W.conj())
            proj=dag(op)@P[2]@op
            for j,M in enumerate([P[1],np.eye(64)-P[2],np.eye(64)]):
                v,z=[rng.normal(size=(8,8))+1j*rng.normal(size=(8,8)) for k in range(2)]
                v/=norm(v)
                z/=norm(z)
                apply=lambda x:(M@x.ravel()).reshape(v.shape)
                def deriv(R):
                    out=cut(v,R)
                    def phi(w):
                        d=cut(apply(gp(w)@spower(z,1-2*w)),R)
                        return sum(np.vdot(spower(x,1+2*w.conjugate()),gp(-w)@y) for x,y in zip(out,d))
                    test=sum(np.vdot(K(x,loggamma),y) for x,y in zip(out,cut(apply(z),R)))
                    dual=np.vdot(v,apply(K(z,loggamma)))
                    t=1.e-5
                    calc=(phi(t)-phi(-t))/(2*t)
                    return test,calc,abs(calc-test+dual)
                u=deriv(P[2])
                w=deriv(proj)
                delta=abs((u[0]-w[0])-(u[1]-w[1]))
                testgap=norm((P[2]-proj)@M,ord=2)*np.sqrt(2)
                gap=norm((P[2]-proj)@v.ravel())*np.sqrt(2)
                ratio=max(norm(spower(a,1-2j*s)-spower(b,1-2j*s))/((1+2*s)*norm(a-b))
                          for a,b in zip(cut(v,P[2]),cut(v,proj)))
                assert max(delta,u[2],w[2])<1.e-6 and ratio<=1+1.e-9
                yield [beta,s,j,delta,max(u[2],w[2]),ratio,gap,testgap]

def resolution():
    yield ["power","radius","projection_error","reconstruction","decomposition","input_gap","sum_cost"]
    rng=np.random.default_rng(351)
    for k in range(1,8):
        n=2**(k+1)
        V=rng.normal(size=n)+1j*rng.normal(size=n)
        V/=norm(V)
        def ortho(i):
            cols=np.eye(n)[:,:i]+.004*rng.normal(size=(n,i))
            a,_=np.linalg.qr(cols,mode="reduced")
            return a@a.T
        I=np.eye(n)
        x=n//2
        P=ortho(x)
        Q=ortho(x)
        Z=V.copy()
        out=V*0
        cost=0.
        for j in range(k,-1,-1):
            r=2**j
            R=ortho(x+r)-ortho(x-r)
            M=I-R
            U=M@Z
            Z=R@Z
            out+=U
            cost+=norm((P-Q)@U)
            err=norm(out+Z-V)
            drift=norm((P-Q)@out+(P-Q)@Z-(P-Q)@V)
            gap=norm((P-Q)@V)
            total=cost+norm((P-Q)@Z)
            assert max(err,drift)<1.e-10 and total>=gap-1.e-10
            yield [k,r,norm(P@P-P),err,drift,gap,total]

def spectral():
    yield ["field","beta","width","frequency","delta_gibbs","reflection_error","difference","fourier_bound","skew_error"]
    for h in (.22,1.3):
        ops,J,F=chain(4,2.5,h)
        H=sum(J.values())+sum(F)
        e,U=np.linalg.eigh(H)
        r=e[:,None]-e
        change=lambda a:dag(U)@a@U
        B=change((ops[0][2]+ops[1][2]*.45)/1.45)
        for beta in (.2,1.2):
            om=change(gibbs(H,beta))
            y=change(ops[0][0])@om
            phi=np.tanh(beta*r/4.)
            def delta(M,V):
                return ((1-phi)*M)@V-V@((1+phi)*M)
            err=norm(delta(B,om))
            assert err<1.e-10
            for T in (.5,2.,8.,32.):
                for nu in (-2.,-.3,0.,.3,2.):
                    a=np.exp(-beta*nu/2.)
                    f=B*np.exp(-.5*(T*(r+nu))**2)
                    x=f@y-a*y@f
                    g=(1+a)/2*delta(f,y)
                    b=(phi-(a-1)/(1+a))*f
                    c=(1+a)/2*(b@y+y@b)
                    em=norm(x-g-c)
                    ub=(1+a)*beta/(4*T)*np.exp(-.5)*norm(B)*norm(y)
                    assert em<1.e-10 and norm(x-g)<=ub+1.e-10
                    yield [h,beta,T,nu,err,em,norm(x-g),ub,norm(dag(phi*B)+phi*B)]

def sampling():
    yield ["atoms","T","peak","norm2","row_bound","schur_ratio","sampling_ratio"]
    rng=np.random.default_rng(12375)
    for n in (7,20,80,200):
        for T in (1,2,4,16,64,256):
            for extra in (0.,.1,.4):
                x=np.sort(np.r_[rng.normal(size=n-1),0.])
                w=rng.random(n)
                w=(1-extra)*w/w.sum()+extra*(x==0)
                dx=x[:,None]-x
                peak=max(w[(x>=u)&(x<=u+2/T)].sum() for u in x)
                ker=np.exp(-.5*(T*dx)**2)
                row=max(ker@w)
                root=np.sqrt(w)
                m=max(np.linalg.eigvalsh(root[:,None]*ker*root))
                assert m<=row+1.e-10 and row<=4*peak+1.e-10
                yield [n,T,peak,m,row,m/row,m/peak]

def shells():
    yield ["samples","p","first","actual","bound","scalar_excess","tail_mark"]
    rng=np.random.default_rng(611)
    for count in (10,100,1000):
        for quantile in (0.,.5,.9,.99):
            w=np.exp(rng.uniform(-16,0,count))
            w/=sum(w)
            u=np.exp(rng.uniform(-2,20,count))
            good=u>=np.quantile(u,quantile)
            p=w[good].sum()
            for k in (0,4,12,20,27,35):
                y=u[good]/(2.**k)
                z=sum(np.minimum(1.,y/2.**i) for i in range(60))
                excess=max(z-4*np.log1p(y))
                lhs=w[good]@z
                bound=4*p*np.log1p(w@u/(p*2.**k))
                assert excess<=1.e-11 and lhs<=bound+1.e-11
                yield [count,p,2**k,lhs,bound,excess,w[good]@y]
def levels():
    yield ["lag","first","kappa","finite_sum","scale","ratio","left_tail","right_tail"]
    for lag in (0.,1.,3.,1e3,1e7,1e15):
        for kappa in (.05,.25,.5):
            A=(1+lag)*np.log(np.e+lag)**kappa
            for e in (0,5,10,25,50,100):
                x=A/2.**e
                def w(y):
                    return np.where(y>1.,1.,np.sqrt(y)*(1-np.log(y)))
                m=np.sum(w(x/2.**np.arange(200)))
                scale=1+np.log(x) if x>=1. else w(x)
                b=2.**np.arange(1,401)
                delay=b/np.log(np.e+b)**4
                slope=w((1+delay)*np.log(np.e+delay)**kappa/b)
                assert m<12*scale and slope[-100:].sum()<slope[-200:-100].sum()
                yield [lag,2.**e,kappa,m,scale,m/scale,slope[-200:-100].sum(),slope[-100:].sum()]

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    save=parser.parse_args().save
    for test in (signs,history,derivative,resolution,spectral,sampling,shells,levels,):
        store(test.__name__,test(),save)
