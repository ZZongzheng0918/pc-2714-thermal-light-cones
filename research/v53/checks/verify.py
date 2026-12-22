"""Small matrices and scalar diagnostics for note 53. No asymptotic inference."""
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

def rectangles():
    yield 'cells','origin','pairs','near','error','maxoffset','levels','smallestgap'
    for n in (11,23,45,98,211,321):
        for start in (-211,-9,0,8,19):
            p=start+np.arange(n)
            diff=np.abs(p[:,None]-p[None,:])
            counts=(diff<=8).astype(int)
            near=int(counts.sum())
            k=1
            m=0
            small=99
            while k<=n:
                anc=p//k
                dt=abs(anc[:,None]-anc[None,:])
                pa=anc//2
                use=(dt>8)&(abs(pa[:,None]-pa[None,:])<=8)
                if use.any():
                    m=max(m,int(dt[use].max()))
                    small=min(small,int(dt[use].min())-5)
                counts+=use
                k*=2
            assert m<=17 and small>=4
            yield n,start,n*n,near,check(counts,1),m,k.bit_length()-1,small

def geometry():
    yield 'width','ratio','offset','h','examples','left','right','coarse','primed'
    for d in (256,512,2048,8192,65536):
        for ratio in (16,32,128):
            for offset in (2,3):
                for h in (1,d//256,d//128):
                    c=(ratio+10)*d
                    y=c+np.array([1,h])
                    z=c+np.array([-8*h+1,9*h])
                    a=y[:,None]-np.array([(offset-1)*d+1,offset*d])
                    aa=z-(ratio*d+1)
                    first=c-7*d
                    second=c-d//2
                    l=int((a-2*d-first).min())
                    r=int((second-a-d//4).min())
                    gap=int((z-10*d-aa-ratio*d//4).min())
                    earlier=int((first-z+10*d).min())
                    assert min(l,r)>=d/8 and gap>=ratio*d/8 and earlier>=2*d
                    yield d,ratio,offset,h,4,l,r,gap,earlier

def pinching():
    yield 'sites','h','beta','prefix','u','v','sides','split_scalar','dressed','change','hermitian'
    for n in (3,4):
        for h in (.6,1.1):
            for beta in (.38,.8):
                raw,w,U,P,frame,ops=setup(n,h,beta)
                for k in range(1,n-1):
                    q=frame(k)
                    o,b,g=chain(n-k,2.5,h)
                    H=sum(g)+sum(b.values())
                    psi=gibbs(H,beta)
                    for u,v in ((0.,0.),(.3,-.4),(.86,.12)):
                        for side in range(4):
                            def times(W,s,A):
                                L=unitary(W,s)
                                return L@A@dag(L)
                            def apply(B,D,V):
                                if side&2: V=V@D
                                else: V=D@V
                                if side&1: V=V@B
                                else: V=B@V
                                return V
                            i=times(H,u,o[-2][2])
                            j=times(H,v,o[-1][2])
                            xi=np.vdot(psi,apply(i,j,psi))
                            I=np.eye(2**k)
                            x,y=np.kron(I,i),np.kron(I,j)
                            A,B=U(u,ops[n-2][2]),U(v,ops[n-1][2])
                            q0=np.stack([np.kron(a.reshape(I.shape),psi).ravel()
                                     for a in np.eye(I.size)],axis=1)
                            def comp(Q,C,D):
                                return dag(Q)@np.stack([apply(C,D,z.reshape(w.shape)).ravel()
                                                     for z in Q.T],axis=1)
                            target=xi*np.eye(I.size)
                            err=check(comp(q0,x,y),target)
                            full=comp(q,A,B)
                            assert abs(xi)<=1+1e-9
                            yield n,h,beta,k,u,v,side,err,norm(full-target,2),abs(np.trace(full-target)/I.size),check(dag(A),A)

def strip():
    yield 'n','beta','freq','mode','boundary','factorization','coupled','reordered'
    for n in (3,4,5):
        ops,bonds,terms=chain(n,2.5,.87)
        H=sum(terms)+sum(bonds.values())
        H0=H-sum(A for (i,j),A in bonds.items() if i==0)
        L,R=ops[0][2],ops[0][1]
        B,D=ops[-1][1],ops[-1][2]
        for beta in (.4,1.2):
            for freq in (-.8,.4,1.):
                for mode in (0,1,.5):
                    def calc(G):
                        e,q=np.linalg.eigh(G)
                        p=np.exp(-beta*e)
                        p/=p.sum()
                        def P(z): return (q*p**z)@dag(q)
                        z=mode+1j*freq
                        def tr(x,y): return np.trace(P(1-z)@x@P(z)@y)
                        total=tr(L@B,D@R)
                        A=P(-1j*freq)@(L@B)@P(1j*freq)
                        if mode==0: err=check(total,np.trace(P(1)@A@D@R))
                        elif mode==1: err=check(total,np.trace(P(1)@D@R@A))
                        else: err=0.
                        return err,abs(total-tr(L,R)*tr(B,D)),abs(total-tr(B@L,R@D))
                    a,c,r=calc(H)
                    b,f,_=calc(H0)
                    assert f<1e-8
                    yield n,beta,freq,mode,max(a,b),f,c,r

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


def integrated():
    yield 'n','count','strength','span','mean','psd','summax','energy','split','resolvent','far','slack','lag'
    rng=np.random.default_rng(5701)
    for n in (5,9,14):
        for m in (5,10,19):
            H=rng.normal(size=(n,n))
            H=(H+H.T)/np.sqrt(n)
            I=np.eye(n)
            x=rng.normal(size=n)+1j*rng.normal(size=n)
            x/=norm(x)
            y=rng.normal(size=n)+1j*rng.normal(size=n)
            y/=norm(y)
            R=[(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))/np.sqrt(n*m) for _ in range(m)]
            for span in (0.,.4,1.2):
                U=[unitary(H,span*s) for s in (-1,-.3,0,.3,1)]
                V=[[dag(t)@r@t for t in U] for r in R]
                blocks=[np.hstack(v)/np.sqrt(5) for v in V]
                gram=[b@dag(b) for b in blocks]
                G=[sum(gram[i:],0*I) for i in range(m+5)]
                for a in (1.,4.,40.,200.):
                    N=[np.linalg.inv(I+a*g) for g in G]
                    E=[N[d+4]-N[d] for d in range(m)]
                    mn=min(np.linalg.eigvalsh(q)[0] for q in E)
                    mx=max(np.linalg.eigvalsh(sum(E)))
                    matched=a*sum(norm(dag(B)@N[i]@y)**2 for i,B in enumerate(blocks))
                    assert mn>=-1e-9 and mx<=4+1e-9 and matched<=1+1e-9
                    loss=0.
                    bound=0.
                    gap=0.
                    algebra=0.
                    mean=0j
                    actual=0j
                    test=0j
                    for d in range(m):
                        Q=N[d+1]-N[d]
                        algebra=max(algebra,check(Q,a*N[d]@gram[d]@N[d]+Q@(I+a*G[d+1])@Q))
                        for v in V[d]:
                            mean+=np.vdot(y,v@x)/5
                            actual+=np.vdot(E[d]@y,v@x)/5
                            test+=np.vdot((I-E[d])@y,v@x)/5
                            loss+=abs(np.vdot((I-E[d])@y,v@x))/5
                            cap=np.sqrt(max(0.,np.linalg.eigvalsh(dag(v)@G[d+4]@v)[-1]))
                            bound+=.5*np.sqrt(a)*cap/5
                            gap=max(gap,norm(dag(v)@(I-N[d+4])@y)-.5*np.sqrt(a)*cap)
                    slack=np.sqrt(m/a)+bound-loss
                    assert slack>=-1e-8 and gap<1e-8
                    lag=check(sum(gram),np.mean([dag(t)@sum(r@dag(r) for r in R)@t for t in U],axis=0))
                    yield n,m,a,span,abs(mean),mn,mx,matched,check(mean,actual+test),algebra,gap,slack,lag

def frequencies():
    yield 'S','center','offset','k','w','difference','slope','sign','odd'
    # Unitary Fourier transform. The discrete sum pairs conjugate nodes exactly.
    for S in (2.,5.,32.,500.):
        for center in (.7,1.,1.23):
            f=np.r_[np.linspace(center-.15,center+.15,21),-np.linspace(center-.15,center+.15,21)]
            p=np.exp(-((abs(f)-center)/.1)**2)
            p/=p.sum()
            def w(t): return np.sum(p*np.exp(1j*t*f))
            def k(t): return np.sum(p*np.exp(1j*t*f)/(2j*S*np.sin(f/(2*S))))
            for t in (-2.5,-1.21,-.4,0.,.1,.53,1.,2.6):
                err=check(S*(k(t-.5/S)-k(t+.5/S)),-w(t))
                odd=check(k(t),-k(-t))
                assert abs(k(t).imag)<1e-9
                slope=abs(2*S*np.sin(f/(2*S))).min()
                yield S,center,t,k(t).real,w(t).real,err,slope,float(k(.1).real>0),odd

def layers():
    yield 'groups','widths','scale','current','phase','gram','power','displacement','cross','response'
    for widths in ((3,7),(4,6,11),(2,4,8,12),(3,5,7,9,11)):
        J=len(widths)
        n=2+sum(k-1 for k in widths)
        e,f=np.eye(n)[:2]
        E=np.outer(e,e)
        F=np.outer(f,f)
        M=np.outer(e,f)+np.outer(f,e)
        offset=2
        out=[]
        for k in widths:
            v=np.ones(k)/np.sqrt(k)
            v[0]-=1
            h=np.eye(k)-2*np.outer(v,v)/np.dot(v,v)
            W=np.column_stack([f,*np.eye(n)[offset:offset+k-1]])
            U=W@h
            check(U@np.ones(k)/np.sqrt(k),f)
            out.append(1j*U/np.sqrt(k*J))
            offset+=k-1
        u=np.hstack(out)
        p=norm(u)**2
        check(p,1)
        V=1j*np.sqrt(J)*np.outer(f,e)
        check(V,np.outer(u.sum(axis=1),e))
        for S in (7.,40.,1000.):
            A=np.sqrt(J)/(2*np.sin(1/(2*S)))*F
            def move(t): return np.eye(n)+(np.cos(t/(2*S))-1)*(E+F)+1j*np.sin(t/(2*S))*M
            R=move(-.5)@V@move(.5)
            err=check(move(-1)@A@move(1)-A,(R+dag(R))*.5)
            cross=max(abs((dag(x)@x-np.eye(x.shape[1])/(J*x.shape[1]))).max() for x in out)
            for t in (0.,.19,1.,np.pi/2,2.,-1.):
                y=move(S*t)@e
                val=inner(y,V@y)
                yield J,sum(widths),S,val,check(val,.5*np.sqrt(J)*np.sin(t)),norm(u,2),p,err,cross,inner(y,A@y)/S

def spins():
    yield 'n','h','beta','time','lag','d','emission','power','loss','correlation','adjoint','sign'
    for n in (4,6):
        for h in (.61,1.12):
            for beta in (.74,):
                x,_,U,P,A,R=model(n,h,beta)
                for t in (.47,1.66,3.2):
                    y=U(t,x)
                    for d in ([1,2] if n==6 else [1]):
                        for lag in (.13,.77):
                            S=[-lag,0.,lag]
                            Z=[U(-s,R(d,U(s,y))) for s in S]
                            mean=sum(Z)/len(Z)
                            raw=np.mean([norm(a)**2 for a in Z])
                            power=norm(mean)**2
                            corr=sum(inner(u,v) for u in Z for v in Z)/len(Z)**2
                            assert raw-power>=-1e-9
                            val=inner(y,mean)
                            opposite=np.mean([inner(U(t+s,x),R(d,U(t+s,x),True)) for s in S])
                            reverse=np.mean([inner(U(-1-t-s,x),R(d,U(-1-t-s,x))) for s in S])
                            yield n,h,beta,t,lag,d,raw,power,raw-power,check(corr,power),check(val,opposite),check(val,-reverse)

def center():
    yield 'sites','h','S','choice','terms','direct','imag','forward','joint','phase'
    rng=np.random.default_rng(5313)
    for n in (3,4):
        for h in (.61,1.12):
            x,w,U,P,A,R=model(n,h,.74)
            ops,bond,field=chain(n,2.5,h)
            e,V=np.linalg.eigh(sum(bond.values())+sum(field))
            lam=(e[:,None]-e).ravel()
            xhat=(dag(V)@x@V).ravel()
            # Compress the physical displacement to two disjoint spectral slots.
            @lru_cache(None)
            def col(k):
                i,j=divmod(k,len(e))
                matrix=np.outer(V[:,i],V[:,j].conj())
                return (dag(V)@A(matrix)@V).ravel()
            # In a short chain a prescribed narrow window can be empty.
            # Pick three populated pairs first and detune their separation.
            q=.41
            gap=lam[None,:]-lam[:,None]
            cand=np.argwhere((gap>1e-6)&(gap<.50)&(abs(xhat[:,None]*xhat)>1e-7))
            assert len(cand)>=3
            val=abs(xhat[cand[:,0]]*xhat[cand[:,1]])
            for factor in (1.,1.1,1.23):
                for i,(l,r) in enumerate(cand[np.argsort(-val)[:3]]):
                    S=factor/gap[l,r]
                    offsets=S*gap
                    u=(S*(lam[l]+lam[r])-1)/2
                    def window(p):
                        d=(S*lam-u-p)/q
                        I=np.flatnonzero((abs(d)<1)&(abs(xhat)>1e-13))
                        return I,xhat[I]*np.exp(1-1/(1-d[I]**2))
                    L,y=window(0)
                    M,z=window(1)
                    xi=offsets[np.ix_(L,M)]
                    assert np.all(xi>0) and not set(L)&set(M)
                    B=np.array([col(int(k))[L] for k in M]).T
                    target=-np.vdot(y,B@z)/S
                    jump=np.expm1(1j*xi/S)*B
                    noise=rng.normal(size=B.shape)+1j*rng.normal(size=B.shape)
                    m=-1/(2j*S*np.sin(xi/(2*S)))
                    a=y*np.exp(-.5j*lam[L])
                    b=z*np.exp(-.5j*lam[M])
                    first=np.vdot(a,(m*(jump+noise))@b)
                    last=np.vdot(b,(dag(m)*dag(jump-noise))@a)
                    forward=check(np.vdot(a,(m*jump)@b),target)
                    joint=check(.5*(first+last).real,target.real)
                    phase=check(m*np.exp(-.5j*xi/S)*np.expm1(1j*xi/S),-1/S)
                    yield n,h,S,i,xi.size,target.real,target.imag,forward,joint,phase

def exterior():
    yield 'n','widths','fraction','tail','strength','inside','coherent','compensation','leak','balance','commute','split','cross','deficit'
    rng=np.random.default_rng(5341)
    for n in (16,26):
        for m in (6,10,14):
            X=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
            Z=np.linalg.qr(X)[0]
            I=np.eye(n)
            for frac in (.16,.53):
                r=int(frac*n)
                P=np.diag((np.arange(n)<r).astype(float))
                y=P@(rng.normal(size=n)+1j*rng.normal(size=n))
                y/=norm(y)
                for tail in (0.,.08):
                    Q=I-P
                    Q[-2:,-2:]=0
                    W=I-P-Q
                    V=(I+(tail-1)*W)@Z
                    for a in (1.,20.,500.):
                        N=[np.linalg.inv(I+a*V[:,d:]@dag(V[:,d:])) for d in range(m+4)]
                        E=[N[d+4]-N[d] for d in range(m)]
                        inside=norm(P@V)**2
                        def coherent(S):
                            return sum(norm((S@V[:,j::4]).sum(axis=1))**2 for j in range(4))
                        def cross(S):
                            return 2*sum(inner(S@V[:,j],S@V[:,k]) for j in range(m) for k in range(j+4,m,4))
                        F=-cross(Q)
                        B=coherent(P)
                        bal=check(B-inside-F,cross(I)-cross(W))
                        err=check(B,inside+cross(P))
                        comm=max(check(Q@e@y,(Q@e-e@Q)@y) for e in E)
                        leak=sum(inner(Q@e@y,Q@V[:,j]) for j,e in enumerate(E))
                        actual=sum(inner(e@y,V[:,j]) for j,e in enumerate(E))
                        rem=sum(inner(e@y,(P+W)@V[:,j]) for j,e in enumerate(E))
                        deficit=actual-leak-2*(np.sqrt(inside)+norm(W@V))
                        assert deficit<=1e-9
                        yield n,m,frac,tail,a,inside,B,F,leak,bal,comm,check(actual,leak+rem),err,deficit

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    config=parser.parse_args()
    for table in (rectangles,geometry,pinching,strip,integrated,frequencies,layers,spins,center,exterior,):
        store(table.__name__,table(),config.save)
