"""Finite checks of the identities in note 52. No asymptotic inference."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse
from gibbs import spinmaps,setup
from functools import lru_cache

def inner(x,y):
    return float(np.vdot(x,y).real)

def check(x,y,tol=4e-9):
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

def projection():
    yield 'sites','field','beta','cut','dense','square','orth','gibbs','nonnest'
    rng=np.random.default_rng(5214)
    for h in (.55,1.05):
        for beta in (.37,.87):
            for n in (3,4):
                raw,w,U,P,A,R=model(n,h,beta)
                P0=setup(n,h,beta)[3]
                v=rng.normal(size=raw.shape)+1j*rng.normal(size=raw.shape)
                v/=norm(v)
                for i in range(1,n):
                    r=P(i,v)
                    yield n,h,beta,i,check(r,P0(i,v)),check(P(i,r),r),check(np.vdot(r,v-r),0),check(P(i,w),w),norm(r-P(i+1,r))

def current():
    yield 'sites','field','time','value','adjacent','bulk','end','identity','adjoint','drop_end','reversed'
    for n in (4,5,6):
        for h in (.61,1.12):
            raw,_,U,P,A,R=model(n,h,.74)
            for t in (.33,1.27,2.03):
                x=U(t,raw)
                y=U(1,x)
                V=U(-1,A(y))-A(x)
                widths=[2**j for j in range((n-1).bit_length())]
                def total(mode):
                    return sum(((R(d,x,False,mode)+R(d,x,True,mode))*.5
                       for d in ([1] if mode=='adjacent' else widths)),np.zeros_like(x))
                adj,bulk,end=[total(k) for k in ('adjacent','inside','end')]
                err=check(V,adj+bulk+end)
                z=U(-t,raw)
                dual=max(check(np.vdot(z,R(d,x)),np.vdot(R(d,z,True),x)) for d in widths)
                yield n,h,t,inner(x,V),inner(x,adj),inner(x,bulk),inner(x,end),err,dual,norm(V-adj-bulk),check(inner(y,A(y))-inner(x,A(x)),inner(x,V))

def order():
    yield 'field','start','lag','prior','next','overlap','other_order','emitted','received','adjoint','phase'
    for h in (.61,1.12):
        raw,_,U,P,A,R=model(6,h,.74)
        for t in (.13,.97,2.67):
            x=U(t,raw)
            z=U(t+.65,raw)
            v=R(2,x)
            old=R(1,x)
            assert norm(v)>1e-8
            for tau in (-1.21,-.3,0.,.3,1.21):
                y=U(tau,v)
                emit=R(1,y)
                rec=R(1,y,True)
                other=R(2,U(tau,old))
                ov=np.vdot(R(1,z),y)
                yield (h,t,tau,norm(v),norm(emit),norm(rec),norm(other),inner(z,emit),
                       ov.real,check(ov,np.vdot(z,rec)),ov.imag)

def kernel():
    yield 'n','g0','step','lower','direct','residual','gram','split','forward','normalization'
    rng=np.random.default_rng(271452)
    for n in (3,8,17,43,96):
        i=np.arange(n)
        for a in (.125,.25,.5,1.):
            L=np.where(i[:,None]<=i[None,:],2.**(a*(i[:,None]-i[None,:])),0.)
            x=rng.uniform(size=n)
            x=x/norm(x)
            rows=L.sum(axis=1)
            cols=L.sum(axis=0)
            C=max(max(rows),max(cols))
            for g in (1,2,n//2+1,n):
                K=L.copy()
                K[g:,:]=0.
                K[:,:g]=0.
                K*=rng.random((n,n))>.2
                y=K@x
                p=norm(L@x)
                proof=rows*(L@(x**2))
                assert min(proof-(L@x)**2)>-1e-10
                assert p<=C+1e-10
                r=check(sum(L@(x**2)),cols@(x**2))
                cap=sum(2**(-a*j) for j in range(1,n+1))/np.sqrt(1-2**(-2*a))
                assert sum(y)<=cap+1e-10
                yield n,g,a,min(proof-(L@x)**2),p,r,norm(L,2),sum(y),cap,C

def tent(w,sep):
    return w*(2*np.maximum(1-abs(sep/w-2),0)+np.maximum(1-abs(sep/w-3),0))

def chart(pos,V):
    sep=pos[:,None]-pos[None,:]
    ans={}
    for j in range(int(np.ceil(np.log2(max(pos))))+1):
        d=2**j
        K=tent(d,sep)
        if K.any():
            ans[d]=dag(V)@(K*V)-(K*dag(V))@V
    return ans

def star_data(m):
    r=np.array([2.**(m+3*j) for j in range(1,m+1)])
    f=np.eye(m+1,dtype=complex)[0]
    g=np.r_[0.,1/r]
    G=np.outer(f,g)+np.outer(g,f)
    omega=norm(g)
    u=g/omega
    B=np.outer(u,u)+np.outer(f,f)
    def evolve(t):
        return np.eye(m+1)+1j*np.sin(t*omega)*G/omega-2*np.sin(.5*t*omega)**2*B
    X=(f+1j*np.r_[0.,np.ones(m)/np.sqrt(m)])/np.sqrt(2)
    return r,G,evolve,X

def star():
    yield 'leaves','root','factor','derivative','mean','scaled','bound','synthesis','unit','initial','split_sum'
    for m in range(2,13):
        r,G,U,x=star_data(m)
        pos=np.r_[0.,r]
        A=np.diag(pos)
        H=1j*(A@G-G@A)
        derivative=inner(x,H@x)
        R=chart(pos,U(1.))
        joint=np.hstack(list(R.values()))
        g=r[m//2]/2
        D=np.hstack([b for d,b in R.items() if d>=g])
        val=sum(norm(b@U(.7*d)@D,2)+norm(dag(b)@U(.7*d)@D,2) for d,b in R.items() if d<g)
        for f in (.05,.2,.5,1.):
            t=f*np.sqrt(r[0])
            V=U(t)
            delta=(V-np.eye(m+1))@x
            # Evaluate the difference by polarization to avoid subtracting distant moments.
            avg=inner(2*x+delta,A@delta)/t
            bound=t*norm(G,2)*np.sqrt(m)
            assert abs(avg-derivative)<=bound+1e-7
            yield m,r[0],f,derivative,avg,avg/np.sqrt(m),bound,norm(joint,2),check(dag(V)@V,np.eye(m+1)),check(derivative,np.sqrt(m)),val

def reverse():
    yield 'r','ratio','big_after_small','small_after_big','linear','back','adjoint','unit'
    for j in range(3,13):
        r=2**j
        for ratio in (8,32,128,512):
            s=r*ratio
            G=np.array([[0.,1/r,0],[1/r,0.,1/s],[0,1/s,0]])
            w=np.sqrt(r**(-2)+s**(-2))
            U=np.eye(3)+1j*np.sin(w)*G/w-2*np.sin(w*.5)**2*(G@G)/w**2
            A=chart(np.array([0,r,r+s]),U)
            S,B=A[r//2],A[s//2]
            l=norm(B@S,2)
            p=norm(S@B,2)
            assert abs(l-4)<10/r and p<10/r
            yield r,ratio,l,p,abs(l-4),p*r,norm(dag(S)@B,2),check(dag(U)@U,np.eye(3))

def field():
    yield 'leaves','times','sign','first','after','subtracted','time_change','adjoint','cost','symmetry'
    for m in (3,5,7,9):
        r,G,U,x=star_data(m)
        R=chart(np.r_[0.,r],U(1))
        y=1j*G@x/norm(G@x)
        for N in (5,9,12):
            for sign in (-1,1):
                first=after=removed=lhs=rhs=dual=cost=0.
                fields={d:[dag(b)@U(i)@x for i in range(N)] for d,b in R.items()}
                cost=sum(sum(norm(v)**2 for v in a) for a in fields.values())/N
                for j,(d,b) in enumerate(R.items()):
                    lag=sign*(j%4)
                    def z(i):
                        return sum(B@fields[D][i] for D,B in R.items() if D>=d)
                    for k in range(N):
                        X,Y=U(k)@x,U(k)@y
                        i=k-lag
                        v=U(lag)@z(i) if 0<=i<N else np.zeros_like(x)
                        lhs+=norm(b@v)**2
                        if 0<=k+lag<N:
                            rhs+=norm(b@U(lag)@z(k))**2
                        first+=inner(Y,b@X)
                        after+=inner(Y,b@(X-v))
                        removed+=inner(dag(b)@Y,v)
                        dual+=inner(dag(b)@Y,X)
                yield m,N,sign,first/N,after/N,removed/N,check(lhs,rhs),check(first,dual),cost,check(first,after+removed)

def residual():
    yield 'dimension','labels','beta','split','weight','fit','dual','support','distance','step_slack','energy'
    rng=np.random.default_rng(5252)
    for n in (8,16):
        for k in (3,6):
            frames=[rng.normal(size=(n,2))+1j*rng.normal(size=(n,2)) for _ in range(k)]
            x=rng.normal(size=n)+1j*rng.normal(size=n)
            x/=norm(x)
            for B in (.1,.25,.5,1.):
                z0=np.zeros_like(x)
                for j in range(k):
                    M=np.hstack(frames[j:])/np.sqrt(n*k)
                    u,s,v=np.linalg.svd(M,full_matrices=False)
                    U=dag(u)@x
                    def coeff(a): return dag(v)@(s*U/(s**2+a))
                    if norm(coeff(0))<=B:
                        lam=0.
                    else:
                        a,b=0.,100.
                        for _ in range(85):
                            c=(a+b)/2
                            if norm(coeff(c))>B: a=c
                            else: b=c
                        lam=b
                    y=coeff(lam)
                    z=x-M@y
                    val=norm(dag(M)@z)
                    step=norm(z)**2-norm(z0)**2-norm(z-z0)**2
                    assert step>=-1e-9 and val<=.25/B+1e-9
                    yield n,k,B,j,lam,norm(y),val,check(B*val,inner(z,x-z)),norm(z),step,check(inner(z,x-z),.25-norm(z-x/2)**2)
                    z0=z

def gridtest():
    yield 'cuts','width','mode','error','total','maximum'
    for n in (7,12,21,54,90):
        for d in (1,2,4,8):
            for mode in (1,2,3):
                E=np.zeros((n+1,n+1))
                for q in range(d):
                    groups=grids(n,d,q)
                    for i in range(len(groups)-mode):
                        a,b=groups[i],groups[i+mode]
                        E[slice(*b),slice(*a)]+=1
                r=np.arange(n+1)
                sep=r[:,None]-r[None,:]
                T=d*np.maximum(1-np.abs(sep/d-mode),0)
                yield n,d,mode,check(E,T),E.sum(),E.max()

def signed_pairs():
    # The two scales both have physical targets on a six-site chain.
    yield ('field','time','delay','absolute','real','real_abs','combined','receiver',
           'phase','adjoint','drop_identity','mixed_sign','budget','bulk')
    for h in (.61,1.12):
        raw,_,U,P,A,R=model(6,h,.74)
        for t in (.46,1.54,2.54,4.33):
            x=U(t,raw)
            y=U(t+.77,raw)
            test={d:R(d,y,True) for d in (1,2)}
            for dt in (-.4,0.,.37):
                pair=[]
                total=0j
                removed=0j
                direct=0j
                rec=0.
                adj=0.
                cost=0.
                for d in (1,2):
                    tau=d*dt
                    z=U(t-tau,raw)
                    w=np.zeros_like(x)
                    s=np.zeros_like(x)
                    for D in (d,2) if d==1 else (2,):
                        coeff=R(D,z,True)
                        cost+=norm(coeff)**2
                        v=U(tau,R(D,coeff))
                        w+=v
                        p=np.vdot(test[d],v)
                        s+=(p.conjugate()/abs(p) if abs(p)>1e-20 else 0.)*v
                        pair.append(p)
                        rec+=abs(np.vdot(R(d,y),v))
                    total+=np.vdot(y,R(d,s))
                    adj=max(adj,check(np.vdot(y,R(d,w)),np.vdot(test[d],w)))
                    removed+=np.vdot(y,R(d,x-w))
                    direct+=np.vdot(y,R(d,x))
                p=np.array(pair)
                yield (h,t,dt,sum(abs(p)),sum(p.real),sum(abs(p.real)),abs(sum(p)),rec,
                       check(total,sum(abs(p))),adj,check(direct,removed+sum(p)),
                       float(min(p.real)<0<max(p.real)),cost,abs(direct))

def inverses():
    # No commutation between the different positive summands is assumed.
    yield ('dim','widths','strength','span','diagonal','tail','window','variation',
           'identity','order','slack','noncommuting','reconstruct')
    rng=np.random.default_rng(272652)
    for dim in (7,13):
        for n in (5,11,32):
            B=[(rng.normal(size=(dim,3))+1j*rng.normal(size=(dim,3)))/np.sqrt(n*3) for i in range(n)]
            A=[v@dag(v) for v in B]
            I=np.eye(dim)
            x=rng.normal(size=dim)+1j*rng.normal(size=dim)
            x/=norm(x)
            c=norm(A[0]@A[1]-A[1]@A[0])
            for lam in (.25,1.,7.,64.,1024.):
                T=[np.linalg.inv(I+lam*sum(A[i:],np.zeros_like(I))) for i in range(n+1)]
                y=[v@x for v in T]
                tail=max(lam*sum(norm(dag(B[j])@y[i])**2 for j in range(i,n)) for i in range(n))
                rec=max(check(x-y[i],lam*sum(a@y[i] for a in A[i:])) for i in range(n))
                assert tail<=.25+1e-10
                diagonal=lam*sum(norm(dag(B[i])@y[i])**2 for i in range(n))
                assert diagonal<=1+1e-10
                for k in (1,2,4,8):
                    order=1.
                    slack=1.
                    window=0.
                    variation=0.
                    error=0.
                    for i in range(n):
                        j=min(i+k,n)
                        Q=T[j]-T[i]
                        W=lam*T[i]@sum(A[i:j])@T[i]
                        Z=Q@np.linalg.inv(T[j])@Q
                        error=max(error,check(Q,W+Z))
                        order=min(order,np.linalg.eigvalsh(Q)[0])
                        slack=min(slack,inner(x,Q@x)-norm(Q@x)**2)
                        window+=inner(x,W@x)
                        variation+=norm(Q@x)**2
                    assert min(order,slack)>=-1e-10 and window+variation<=k+1e-9 and c>0
                    yield dim,n,lam,k,diagonal,tail,window,variation,error,order,slack,c,rec

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    config=parser.parse_args()
    for table in (projection,current,order,kernel,star,reverse,field,residual,gridtest,signed_pairs,inverses,):
        store(table.__name__,table(),config.save)
