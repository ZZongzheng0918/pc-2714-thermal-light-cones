"""Small matrices and scalar diagnostics for note 54. No asymptotic inference."""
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


def profile(a,q=.38):
    z=a/q
    return np.exp(1-1/np.maximum(1-z*z,1.e-6))

def signed_checks(T,x,w,p,t,delta):
    # Each row of x corresponds to a fixed output. T includes the half-step phase.
    f=profile(x+w+1-2*p)*np.exp(1j*t*x)
    T1=T.sum(axis=1)
    g=lambda v: np.sum(T*v,axis=1)
    direct=.5*(norm(g(f))**2+norm(g(f.conj()))**2)
    boundary=inner(T1,g(abs(f)**2))
    W= -.5*(T[:,:,None].conj()*T[:,None,:]).real*abs(f[:,:,None]-f[:,None,:])**2
    diff=abs(x[:,:,None]-x[:,None,:])/delta
    z=np.clip(diff-1,0,1)
    mask=z*z*(3-2*z)
    cross=W.sum()
    removed=(W*(1-mask)).sum()
    kept=(W*mask).sum()
    e1=check(direct,boundary+cross)
    e2=check(direct,boundary+kept+removed)
    return direct,boundary,kept,removed,e1,e2

def spectral():
    yield 'm','p','time','hole','centered','power','boundary','cross','lost','identity','split'
    rng=np.random.default_rng(5401)
    for m in (6,11,25):
        x=rng.uniform(-2,2,size=(m,m))
        x[:,0]=-1
        x[:,1]=1.
        x[:,2]=1.02
        T=(rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))/m
        for p in (0,1):
            for t in (0.,.38,3.5):
                for delta in (.03,.12,.5):
                    for center in (0,1):
                        A=T-center*T.mean(axis=1,keepdims=True)
                        data=signed_checks(A,x,.06,p,t,delta)
                        if center:
                            check(data[1],0.)
                        yield m,p,t,delta,center,*data

def holes():
    yield 'size','time','gap','power','removed','scaled','identity'
    # Only a single close pair at this output, with total amplitude zero.
    for m in (3,7,18,35):
        for t in (0.,.7,3.9):
            for delta in (.2,.1,.03,.01,.003,.001):
                x=np.ones((m,2))
                x[:,0]+=.08
                x[:,1]+=.08+delta*.8
                T=np.tile([1.,-1.],(m,1))/np.sqrt(m)
                a,b,c,l,u,v=signed_checks(T,x,.05,1,t,delta)
                check(c,0.)
                assert abs(l)<500*delta**2
                yield m,t,delta,a,l,l/delta**2,max(u,v)

def temporal():
    yield 'n','S','p','shift','t','power','difference','rotation','offzero'
    rng=np.random.default_rng(5444)
    # A finite Fourier polynomial is used so both evaluation paths are exact.
    for n in (3,8,19):
        freq=rng.uniform(-1,1,n)
        R=(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))/np.sqrt(n)
        X=rng.normal(size=n)+1j*rng.normal(size=n)
        X/=norm(X)
        rot=lambda s:np.exp(1j*s*freq)
        def D(s):
            return rot(-s)*(R@(rot(s)*X))
        nodes=np.linspace(-1,1,9)
        for S in (2.,9.,71.):
            x=S*(freq[None,:]-freq[:,None])
            for p in (0,1):
                for w in (-.21,.06):
                    c=w+1-2*p
                    b=np.exp(-2*nodes**2)*np.cos(4*nodes)
                    b=b.astype(complex)
                    b[4]-=b@np.exp(1j*c*nodes)
                    a=b*np.exp(1j*nodes*c)
                    f=sum(v*np.exp(1j*(x+c)*s) for v,s in zip(b,nodes))
                    for t in (-.7,0.,.22,1.8):
                        y=(R*(np.exp(1j*(t-.5/S)*x)*f))@X
                        times=S*(t+nodes)-.5
                        rows=np.array([D(u) for u in times])
                        r1=check(y,a@rows)
                        r2=check(y,a@(rows-D(S*t-.5)))
                        cor=sum(np.conj(a[i])*a[j]*np.vdot(R@(rot(u)*X),rot(u-v)*(R@(rot(v)*X))) for i,u in enumerate(times) for j,v in enumerate(times))
                        yield n,S,p,w,t,norm(y)**2,max(r1,r2),check(cor,norm(y)**2),check(a.sum(),0.)

def spins():
    yield 'sites','field','width','S','p','t','power','boundary','cross','lost','identity','split','energy','support'
    for n in (4,):
        for h in (.61,.91,1.12):
            X,w,U,P,A,R=model(n,h,.74)
            ops,bond,field=chain(n,2.5,h)
            e,V=np.linalg.eigh(sum(bond.values())+sum(field))
            lam=(e[:,None]-e).ravel()
            xhat=(dag(V)@X@V).ravel()
            ids=np.flatnonzero(abs(xhat)>1.e-10)
            d=1
            def col(k):
                i,j=divmod(k,len(e))
                y=np.outer(V[:,i],V[:,j].conj())
                return (dag(V)@R(d,y)@V).ravel()*xhat[k]
            vals=np.stack([col(int(i)) for i in ids],axis=1)
            gap=lam[ids][None,:]-lam[:,None]
            T=vals*np.exp(-.5j*gap)
            check(norm(T.sum(axis=1)),norm(R(d,U(-.5,X))),tol=1e-8)
            for p in (0,1):
                eligible=(gap*(2*p-1)>.02)&(abs(gap)<.5)
                # Use occupied transitions. A finite chain can have an empty window.
                ind=np.argwhere(eligible & (abs(T)>1e-10))
                assert len(ind)>0
                strengths=abs(T[ind[:,0],ind[:,1]])
                for i,j in ind[np.argsort(-np.round(strengths,12),kind='stable')[:2]]:
                    S=1/abs(gap[i,j])
                    for t in (0.,.45,2.):
                        x=S*gap
                        data=signed_checks(T,x,.04,p,t,.05)
                        # Evaluate the slots row by row independently of the kernel.
                        u=S*lam-.04-(1-p)
                        prof=profile(S*lam[ids][None,:]-u[:,None]-p)
                        phys=lambda t0:np.sum(vals*np.exp(1j*(S*t0-.5)*lam[ids])[None,:]*prof,axis=1)
                        actual=(norm(phys(t))**2+norm(phys(-t))**2)/2
                        yield n,h,d,S,p,t,*data,check(actual,data[0]),np.count_nonzero(prof)


def ortho():
    yield 'm','k','mixing','rank','condition','orth','correction','inside','F','leak','balance','fraction','split','rank_slack'
    rng=np.random.default_rng(5451)
    for m in (3,6,15,28):
        N=2*m
        for k in (0,2,4):
            s=2.**(-k)
            for eps in (.01,.08,.2):
                V=rng.normal(size=(N,m))+1j*rng.normal(size=(N,m))
                V=np.linalg.qr(V)[0]
                M=np.eye(m)+np.tril(rng.normal(size=(m,m)),-1)*eps/np.sqrt(m)
                V=V@M
                V/=norm(V,axis=0)
                V*=s*rng.uniform(.56,.91,size=m)
                W=V.copy()
                for i in range(m-2,-1,-1):
                    Z=V[:,i+1:]
                    W[:,i]-=Z@np.linalg.solve(dag(Z)@Z,dag(Z)@V[:,i])
                A=dag(W)@W
                err=check(A,np.diag(np.diag(A)))
                for r in (1,min(4,N),m):
                    P=np.diag((np.arange(N)<r).astype(float))
                    Q=np.eye(N)-P
                    y=P@(rng.normal(size=N)+1j*rng.normal(size=N))
                    y/=norm(y)
                    innerPower=norm(P@W)**2
                    F=-2*sum(inner(Q@W[:,i],Q@W[:,j]) for i in range(m) for j in range(i+1,m))
                    balance=check(norm(P@W.sum(axis=1))**2,innerPower+F)
                    L=raw=frac=inside=0.
                    for i in range(m):
                        w=W[:,i]
                        Ey=w*np.vdot(w,y)/norm(w)**2
                        raw+=inner(y,w)
                        L+=inner(Q@Ey,Q@w)
                        frac+=inner(y,w)*(1-norm(P@w)**2/norm(w)**2)
                        inside+=inner(P@Ey,P@w)
                    slack=r*norm(V,2)**2-norm(P@V)**2
                    assert slack>=-1.e-8 and innerPower<=r*s*s+1.e-8
                    yield m,k,eps,r,np.linalg.cond(dag(V)@V),err,norm(V-W,axis=0).sum(),innerPower,F,L,balance,check(frac,L),check(raw,L+inside),slack

def changing():
    yield 'widths','samples','j','dropped','power','rank','upper','bound','parts','slack'
    rng=np.random.default_rng(5452)
    for m in (5,9,14,33):
        for count in (1,3,8):
            Gr=np.zeros((m,m),complex)
            cost=np.zeros(7)
            dropped=0
            for i in range(count):
                # Each sample uses a new selection of grouped columns.
                U=np.linalg.qr(rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))[0]
                proj=np.linalg.qr(rng.normal(size=(m,m//2)))[0]
                bins=rng.integers(0,8,size=m)
                B=proj.T@U@np.diag(2.**(-bins))
                Gr+=dag(B)@B/count
                dropped+=(bins==7).sum()
                for j in range(7):
                    cost[j]+=norm(B[:,bins==j])**2/count
            vals=np.maximum(0,np.linalg.eigvalsh(Gr)[::-1])
            T=np.cumsum(cost[::-1])[::-1]
            weights=(1+np.arange(7))**1.5
            err=check(weights@cost,T[0]+np.diff(weights)@T[1:])
            for j,t in enumerate(T):
                cut=4.**(-j)
                r=int((vals>cut).sum())
                b=r*cut+vals[r:].sum()
                check(np.minimum(cut,vals).sum(),b)
                assert t<=b+1.e-8
                yield m,count,j,dropped,t,r,b,np.minimum(cut,vals).sum(),err,b-t

def coexist():
    yield 'm','r','S','a','F','signed','power','maxeig','mass','displacement','gram','fraction','orth','lag'
    for m in (2,4,9,16,32):
        N=m+1
        e=np.eye(N)[0]
        U=np.eye(N)[:,1:]
        f=U.sum(axis=1)/np.sqrt(m)
        E=np.outer(e,e)
        F=np.outer(f,f)
        for r in (1,3):
            for S in (51.,302.,1700.):
                n=np.sqrt(m)/(2*np.sin(.5/S))
                A=n*np.outer(e-f,e-f)/2
                G=(F+r*(np.eye(N)-E-F))/S
                V=lambda t:unitary(G,t)
                B=1j*U
                disp=V(-.5)@A@V(.5)-V(.5)@A@V(-.5)
                C=np.outer(B.sum(axis=1),e)
                identity=check(disp,(C+dag(C))/2)
                check(A@(e+f),0.)
                Q=np.eye(N)-E-(F if r==3 else np.eye(N)-E)
                P=np.eye(N)-E-Q
                H=dag(B)@P@B
                gram=check(H,np.ones((m,m))/m if r==3 else np.eye(m))
                cross=-2*sum(inner(Q@B[:,i],Q@B[:,j]) for i in range(m) for j in range(i+1,m))
                check(cross,m-1 if r==3 else 0.)
                ex=dag(B)@V(.5)@B
                lag=norm(np.triu(ex,1),2)
                for a in (1.,9.,200.):
                    T=[np.linalg.inv(np.eye(N)+a*B[:,k:]@dag(B[:,k:])) for k in range(m+1)]
                    Y=1j*f
                    leak=sum(inner(Q@(T[k+1]-T[k])@Y,Q@B[:,k]) for k in range(m))
                    signed=leak/np.sqrt(m)*n/(4*S)
                    fact=check(signed,(a/(1+a))*(1-1/m)*n/(4*S) if r==3 else 0.)
                    yield m,r,S,a,cross,signed,np.trace(H).real,np.linalg.eigvalsh(H)[-1],norm(dag(V(.5))@B,axis=0).min()/np.sqrt(2),identity,gram,fact,check(dag(B)@B,np.eye(m)),lag

def selection():
    yield 'm','kmax','H','cost','lost','kept','assignments','lower','upper','phase','support'
    rng=np.random.default_rng(5457)
    for m in (13,24,60):
        for h in (1.,2.,5.):
            for trial in range(6):
                K=4
                N=2*m
                l=np.linspace(-1,1,N)
                l[0]=1.e-7
                U=rng.normal(size=(N,m))+1j*rng.normal(size=(N,m))
                U/=norm(U,axis=0)
                U*=2.**(-rng.uniform(.03,6,size=m))
                Y=np.zeros(N,complex)
                Y[0]=1j
                keep=np.zeros(m,bool)
                cost=phase=far=0.
                lo=1.
                hi=0.
                biggest=0
                for d in range(m):
                    for k in range(24):
                        s=2.**(-k)
                        if 2.**d<16*(h/s)**K:
                            break
                        v=U[:,d]*np.clip(2-abs(l)*h/s,0,1)
                        if norm(v)>s/2:
                            keep[d]=True
                            lo=min(lo,norm(v)/s)
                            hi=max(hi,norm(v)/s)
                            phase=max(phase,check(np.vdot(Y,v),np.vdot(Y,U[:,d])))
                            far=max(far,norm(v[abs(l)>2*s/h]))
                            biggest=max(k,biggest)
                            break
                    if not keep[d]:
                        cost+=abs(np.vdot(Y,U[:,d]))
                assert lo>=.5 and hi<=1.00001 and far<1e-10
                yield m,biggest,h,cost,m-keep.sum(),keep.sum(),trial,lo,hi,phase,far


def packets():
    yield 'sites','h','S','p','sample','rank','power','matched','rest','cross','observed','split','Bessel','kernel'
    n=6
    for h in (.61,1.12):
        X,w,U,P,A,R=model(n,h,.74)
        ops,bonds,field=chain(n,2.5,h)
        eig,V=np.linalg.eigh(sum(bonds.values())+sum(field))
        lam=eig[:,None]-eig
        hat=dag(V)@X@V
        x=lam.ravel()
        y=hat.ravel()
        # Avoid a full four-index spectral tensor.
        occupied=np.argsort(-abs(y),kind='stable')[:180]
        gaps=x[occupied][None,:]-x[occupied][:,None]
        ids=np.argwhere((gaps>.02)&(gaps<.42))
        val=np.array([abs(y[occupied[i]]*y[occupied[j]]) for i,j in ids])
        assert ids.shape[0]>=4
        local=[np.eye(len(w)),*ops[0]]
        for sample,(i,j) in enumerate(ids[np.argsort(-np.round(val,12),kind='stable')[:4]]):
            S=1/gaps[i,j]
            u=x[occupied[i]]*S
            t=.43
            filt=lambda p:profile(S*lam-u-p)*np.exp(1j*(S*t-.5)*lam)
            def slot(p): return V@(hat*filt(p))@dag(V)
            for p in (0,1):
                z=slot(p)
                cy=hat*filt(1-p)
                keep=abs(S*lam-u-(1-p))<=.38
                B=np.stack([(dag(V)@R(d,z)@V)[keep] for d in (1,2)],axis=1)
                W=np.stack([((dag(V)@op@w@V)*filt(1-p))[keep] for op in local],axis=1)
                left,sv,_=np.linalg.svd(W,full_matrices=False)
                rank=np.count_nonzero(sv>max(sv)*1.e-9)
                Q=left[:,:rank]
                M=Q@(dag(Q)@B)
                zz=cy[keep]
                gram=dag(B)@B
                power=norm(B)**2
                a=norm(M)**2
                b=norm(B-M)**2
                cross=2*gram[0,1].real
                err=check(power,a+b)
                obs=check(zz.conj()@B,zz.conj()@M)
                slack=rank*norm(B,2)**2-a
                assert slack>=-1e-9
                yield n,h,S,p,sample,rank,power,a,b,cross,obs,err,slack,check(power+cross,norm(B.sum(axis=1))**2)

def early():
    yield 'sites','h','first','t','front','outside','early','Pcost','Qcost','split','stationarity'
    for n in (4,5,6):
        for h in (.61,1.12):
            X,w,U,P,A,R=model(n,h,.74)
            for first in range(1,n-2):
                # Exactly three consecutive physical cuts, d=1, no formal last target.
                last=lambda v:P(first+2,v)-P(first+1,v)
                def jump(z):
                    return 2*(U(-1,last(U(1,P(first,z))))-last(U(-1,P(first,U(1,z)))))
                for t in (0.,.25,.5,1.,2.):
                    x=U(t,X)
                    J=jump(x)
                    a=P(first,x)
                    b=x-a
                    ja=jump(a)
                    jb=jump(b)
                    yield n,h,first,t,norm(a),norm(b),norm(J),norm(ja),norm(jb),check(J,ja+jb),check(U(t,w),w)


def ordered():
    from math import comb
    yield 'steps','cuts','a','D','upper','final','exact','estimate'
    for k in (2,6,15,42,101):
        for J in (1,2,5,9,14):
            for a in (.0001,.013):
                for rate in (.02,.07,.25):
                    D=rate*J/k
                    b=np.ones(k+1)
                    for j in range(J):
                        b=a+D*np.r_[0.,np.cumsum(b[:-1])]
                    exact=a*sum(comb(k,l)*D**l for l in range(J))+comb(k,J)*D**J
                    cap=a*np.exp(k*D)+(np.e*k*D/J)**J
                    assert b[k]<=cap+1e-11
                    yield k,J,a,D,cap,b[k],check(b[k],exact),cap-b[k]

def block():
    yield 'n','field','steps','len','reflected','initial','final','projected','low','mass','telescope','step','interaction','drop'
    for n in (4,5,6):
        for h in (.61,1.12):
            X,w,U,P,A,R=model(n,h,.74)
            def pos(x):
                return 2*x-P(n-2,x)-P(n-1,x)
            for k in (3,7):
                for d in (.5,1.,2.):
                    for sign in (-1,1):
                        start=sign*.12
                        state=lambda i:U(start+sign*i*d,X)
                        val=lambda x:inner(x,pos(x))
                        B=lambda x:U(-sign*d,pos(U(sign*d,x)))-pos(x)
                        first=val(state(0))
                        last=val(state(k))
                        l=r=low=mass=step=inter=kept=0.
                        for i in range(k):
                            x=state(i)
                            b=P(1+i%(n-3),x)
                            y=x-b
                            j=inner(x,B(x))
                            z=inner(y,B(y))
                            e=inner(b,B(b))+2*inner(y,B(b))
                            l+=j
                            r+=z
                            small=norm(y)**2<.25
                            low+=z if small else 0
                            kept+=0 if small else z
                            mass+=norm(y)**2
                            step=max(step,check(j,val(state(i+1))-val(x)))
                            inter=max(inter,check(j-z,e))
                        yield n,h,k,d,sign,first,last,r,low,mass/k,check(last-first,l),step,inter,check(kept,r-low)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    config=parser.parse_args()
    for table in (spectral,holes,temporal,spins,ortho,changing,coexist,selection,packets,early,ordered,block,):
        store(table.__name__,table(),config.save)
