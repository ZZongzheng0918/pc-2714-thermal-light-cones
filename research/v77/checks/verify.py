"""Finite controls for operator degree, tilted thermal laws and currents. No network."""
from pathlib import Path
import sys,argparse,itertools,math
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,projection,chain,gibbs,tensor,I,X,Y,Z
def settings():
    for j in range(100):
        yield j,(.095,.31,.57,.83,1.19)[j%5],(.1,.24,.51,.81,1.13)[(j//5)%5],(1.7,3.2,5.,8.3)[j//25]
def data(n,h,beta):
    ops,bonds,fields=chain(n,2.5,h)
    H=sum(bonds.values())+sum(fields)
    E,W=np.linalg.eigh(H.real)
    Om=gibbs(H,beta)
    return ops,H,Om,E,W
def words(n):
    masks=[]
    P=[]
    for v in itertools.product(range(4),repeat=n):
        flips=[int(a in (1,2)) for a in v]
        signs=[int(a in (2,3)) for a in v]
        m=signs+[flips[0]]+[int(a!=b) for a,b in zip(flips,flips[1:])]
        masks.append(m)
        P.append(tensor([(I,X,Y,Z)[i] for i in v]))
    m=np.array(masks)
    assert len(set(tuple(x) for x in m))==4**n
    return np.stack(P),m
def cnorm(x):
    return norm(x,2)
def entropy(A):
    a=np.linalg.eigvalsh((A+dag(A))/2)
    a=a[a>1e-14]
    return -np.dot(a,np.log(a))
def thermal():
    yield "case h beta k step tracial rho minrayleigh best extrapolate span heldout coeff test probe".split()
    n=4
    P,m=words(n)
    D=m.sum(axis=1)
    for j,h,beta,S in settings():
        rng=np.random.default_rng(775000+j)
        ops,H,Om,e,U=data(n,h,beta)
        probes=[x for x,_,_ in ops]+[ops[0][2]]+[a[2]@b[2] for a,b in zip(ops,ops[1:])]
        k=1+(j//25)%3
        idx=D<=k
        A=P[idx]
        gram=(A@Om).reshape(len(A),-1)
        gram=gram.conj()@gram.T
        mine=np.linalg.eigvalsh(gram)[0]
        assert mine>0
        R=np.linalg.cholesky(gram)
        v=rng.normal(size=len(A))+1j*rng.normal(size=len(A))
        v/=norm(v)
        for step in range(100):
            # Inverse iteration for the smallest thermal/tracial ratio.
            v=np.linalg.solve(dag(R),np.linalg.solve(R,v))
            v/=norm(v)
            B=(v@A.reshape(len(A),-1)).reshape(2**n,-1)
            C=dag(B)@B
            ratio=norm(B@Om)**2
            assert ratio>=mine-1e-10
            test=np.vdot(v,gram@v).real
            assert abs(test-ratio)<1e-10
            # Pauli channel interpolation with two independent constructions.
            alpha=P.conj().reshape(len(P),-1)
            coeff=(alpha@C.ravel())/len(C)
            degree=np.max(abs(coeff[D>2*k]))
            assert degree<1e-10
            grid=np.linspace(.4,1.,2*k+1)
            poly=np.bincount(D,weights=(coeff*(P.reshape(len(P),-1)@(Om@Om).T.ravel())).real)
            val=np.polynomial.polynomial.polyval(grid,poly)
            ext=0.
            for i,s in enumerate(grid):
                others=np.delete(grid,i)
                ext+=val[i]*np.prod(-others/(s-others))
            s=rng.uniform(0,1)
            Z0=C
            for a in probes: Z0=((1+s)*Z0+(1-s)*a@Z0@a)*.5
            res=abs(np.trace(Om@Z0@Om)-np.polynomial.polynomial.polyval(s,poly))
            assert res<1.e-9 and abs(ext-1)<1.e-7
            yield (j,h,beta,k,step+1,norm(B)**2/len(B),ratio,mine,ratio-mine,abs(ext-1),
                   len(A),res,degree,test,s)

def reduced(Y,m,n):
    d=2**m
    q=2**(n-m)
    Z0=Y.reshape(d,q,d,q)
    L=Z0.transpose(0,1,2,3).reshape(d,-1)
    R=Z0.transpose(2,0,1,3).reshape(d,-1)
    return L@dag(L),R@dag(R)

def evolution():
    yield "case h beta T step time degree0 low high nonlinear right_entropy left_entropy pre_cost post_cost min_probe energy same_phase".split()
    m=3
    n=5
    P,mask=words(m)
    perm=np.argsort(mask.sum(axis=1),kind="stable")
    for j,h,beta,S in settings():
        ops,H,Om,e,U=data(n,h,beta)
        rho=Om@Om
        _,H0,Om0,E0,W0=data(m,h,beta)
        E0=beta*E0+np.log(np.exp(-beta*E0).sum())
        log0=(W0*E0)@W0.T
        Q=np.linalg.qr((P[perm]@Om0).reshape(len(P),-1).T)[0]
        r=(mask.sum(axis=1)<=2).sum()
        d=2**m
        ops0=ops[0][1]
        G=[]
        B=np.eye(len(H))
        for x,y,z in ops:
            G.extend([B@z,B@y])
            B=B@x
        G=np.stack(G)
        strings=(G@Om).reshape(2*n,-1)
        z=ops[0][2]
        for step in range(100):
            t=S*step/99
            V=(U*np.exp(1j*t*e))@U.T
            A=V@ops0@dag(V)
            Y=A@Om
            b=(strings.conj()@Y.ravel()).real
            res=norm(Y.ravel()-b@strings)**2
            assert abs(res+b@b-1)<1e-10
            R=Y.reshape(d,2**(n-m),d,2**(n-m)).transpose(0,2,1,3).reshape(d*d,-1)
            weights=norm(dag(Q)@R,axis=1)**2
            assert abs(weights.sum()-1)<1e-10
            L,K=reduced(Y,m,n)
            ll=-entropy(L)+np.trace(L@log0).real
            rr=-entropy(K)+np.trace(K@log0).real
            assert min(ll,rr)>-1e-10
            ex=np.trace(H@(A@rho@A-rho)).real*beta
            assert ex>=-1e-9
            assert abs(ex-beta*np.trace(H@(ops0@rho@ops0-rho)).real)<1.e-9
            yield (j,h,beta,S,step+1,t,weights[0],weights[:r].sum(),weights[r:].sum(),res,
                   rr,ll,entropy(K),entropy(L),norm(A@z-z@A,2),ex,abs(norm(A@Om)-1))

def phases():
    yield "case h beta T step opt signed purity raw margin cap minop undo gram".split()
    # Use actual cut projections throughout this small current test.
    n=4
    for j,h,beta,S in settings():
        ops,J,f=chain(n,2.5,h)
        _,H,Om,e,U=data(n,h,beta)
        Q=[]
        for i in range(1,n):
            C,err,_,_=projection(n,J,f,range(i),beta,steps=48)
            assert err<1e-8
            Q.append((np.eye(4**n)-C@dag(C)).real)
        Tmat=sum(Q)
        L=np.kron(H.real,np.eye(2**n))-np.kron(np.eye(2**n),H.real)
        J0=Tmat@L-L@Tmat
        Jnorm=cnorm(J0)
        vec=(U.T@(1j*ops[0][1]@Om)@U).ravel()
        t=np.linspace(-S,S,101)
        data0=(np.exp(1j*t[:,None]*(e[:,None]-e).ravel())*vec)@np.kron(U,U).T
        assert norm(data0.conj()-data0[::-1])<1e-10
        p=np.einsum('ij,ij->i',data0.conj(),data0@(1j*J0).T).real
        ids=np.arange(51,101)
        rng=np.random.default_rng(777010+j)
        c=rng.uniform(.1,1.,50)
        c/=c.sum()
        # Projected smooth tilt towards high positive rates with a uniform floor.
        for z in range(100):
            c*=np.exp(.035*(p[ids]-p[ids].max()))
            c=c/c.sum()*.998+.002/len(c)
            val=c@p[ids]
            w=c[:,None]**.5*data0[ids]
            # Compute nonzero spectrum of the imaginary part by a thin QR.
            A=np.concatenate([w.real,w.imag],axis=0).T
            R=np.linalg.qr(A,mode="r")
            B=R[:,50:]@R[:,:50].T
            skew=B-B.T
            cap=abs(np.linalg.eigvalsh(1j*skew)).sum()
            gram=norm(w@dag(w))**2
            paired=(c@p[ids]+c@p[100-ids])/2
            assert abs(paired)<1.e-9 and cap<=1+1e-9 and abs(val)<=cap*Jnorm+1.e-9
            yield (j,h,beta,S,z+1,max(p[ids]),val,gram,c.sum(),Jnorm*cap-abs(val),cap,Jnorm,abs(paired),abs(norm(w)-1))

def system(h,beta):
    n=4
    ops,H,Om,e,U=data(n,h,beta)
    _,J,f=chain(n,2.5,h)
    cuts=[]
    for i in (2,3):
        C,err,_,_=projection(n,J,f,range(i),beta,steps=48)
        cuts.append((C@dag(C)).real)
    D=cuts[1]-cuts[0]
    d=len(H)
    gen=np.kron(H.real,np.eye(d))-np.kron(np.eye(d),H.real)
    B=np.kron(U,U)
    w=(e[:,None]-e[None,:]).ravel()
    start=(1j*ops[0][1]@Om).ravel()
    strings=[]
    R=np.eye(d)
    for a,b,c in ops:
        strings.extend([1j*R@c@Om,1j*R@b@Om])
        R=R@a
    G=np.stack(strings).reshape(2*n,-1)
    def linear(y):
        return (y@G.conj().T).real@G
    return H,Om,D,gen,B,w,start,linear

def tracecost(y,cols,g):
    # Time-dependent covariance in each of the two physical slots.
    q=np.vdot(y,y).real
    if q<1.e-23:
        return 0.,np.zeros(len(cols))
    r=np.zeros(len(cols))
    E=0.
    for side in (0,2):
        def row(x):
            return np.moveaxis(x.reshape(4,4,4,4),side,0).reshape(4,-1)
        x=row(y)
        p=x@dag(x)
        e,V=np.linalg.eigh((p+dag(p))/2)
        e=np.maximum(e,0.)
        eps=1.e-9
        ell=(V*np.log((e+eps)/(q+4*eps)))@dag(V)-g
        E+=np.dot(e+eps,np.log((e+eps)/(q+4*eps)))-np.trace(p@g).real
        for i,a in enumerate(cols):
            r[i]+=2*np.vdot(ell@x,row(a)).real
    return E+8*1.e-9*np.log(4.),r

def source():
    yield "case h beta T step time separation derivative bulk boundary cut force signed gross cancellation centered adjoint reversal cost".split()
    _,J,f=chain(4,2.5,1.)
    K=sum(q for (a,b),q in J.items() if a<2<=b)
    M=1j*(np.kron(K,np.eye(16))-np.kron(np.eye(16),K))
    for j,h,beta,T in settings():
        H,Om,D,L,B,w,start,linear=system(h,beta)
        _,H0,_,E,_=data(2,h,beta)
        g=-beta*H0-np.eye(4)*np.log(np.exp(-beta*E).sum())
        t=np.linspace(.01,T,100)
        dt=1e-5
        v=(np.exp(1j*t[:,None]*w)*(start@B))@B.T
        r=v-linear(v)
        dv=v@(1j*L)
        dr=dv-linear(dv)
        y=r@D.T
        dy=dr@D.T
        bulk=y@(1j*L-M).T
        bd=y@M.T
        cut=r@(D@(1j*L)-(1j*L)@D).T
        force=(dr-r@(1j*L))@D.T
        chk=norm(dy-bulk-bd-cut-force,axis=1)
        assert chk.max()<1e-9
        def act(a):
            v=(np.exp(1j*(t+a)[:,None]*w)*(start@B))@B.T
            return (v-linear(v))@D.T
        pm=act(dt)
        mm=act(-dt)
        rev=norm(linear(v.conj())-linear(v).conj(),axis=1)
        for a in range(100):
            val,cost=tracecost(y[a],[bulk[a],bd[a],cut[a],force[a],dy[a]],g)
            deriv=(tracecost(pm[a],[],g)[0]-tracecost(mm[a],[],g)[0])/(2*dt)
            gross=abs(cost[1:4]).sum()
            adj=abs(cost[-1]-sum(cost[:4]))
            diff=abs(cost[-1]-deriv)
            assert abs(cost[0])<1e-9 and diff<1e-6 and adj<1e-9 and rev[a]<1e-9
            yield (j,h,beta,T,a+1,t[a],chk[a],deriv,*cost[:4],cost[-1],gross,
                   gross-abs(cost[-1]),diff,adj,rev[a],val)

def band():
    yield "case h beta T step width ratio gaussian kernel flow norm0 norm1 signed unsigned even boundary".split()
    # Finite energy-gap array, Gaussian control and a compactly supported multiplier.
    for j,h,beta,T in settings():
        H,Om,D,L,B,w,v,lin=system(h,beta)
        D=B.T@D@B
        start=B.T@v
        J=1j*(w[None,:]-w[:,None])*D
        gap=w[:,None]-w
        weight=abs(D*start[None,:])**2
        take=weight.ravel()
        rng=np.random.default_rng(j+77800)
        ix=rng.choice(len(take),2048,p=take/take.sum())
        g=gap.ravel()[ix]
        d=D.ravel()[ix]
        z=J.ravel()[ix]
        def window(x):
            u=np.clip(abs(x)-1.,0.,1.)
            return 1-10*u**3+15*u**4-6*u**5
        probe=rng.normal(size=len(g))
        for k,a in enumerate(np.geomspace(.025,9.,100)):
            b=a*(T+1)
            a0=window(a*g)
            a1=window(b*g)
            y=np.divide(1j*(a0-a1),g,out=np.zeros(len(g),complex),where=g!=0)
            err=norm(a0*d-a1*d-y*z)
            eps=norm((np.exp(-.5*(a*g)**2)-np.exp(-.5*(b*g)**2))*d-
                     np.divide(1j*(np.exp(-.5*(a*g)**2)-np.exp(-.5*(b*g)**2)),g,
                               out=np.zeros(len(g),complex),where=g!=0)*z)
            outside=(abs(g)<1/b)|(abs(g)>2/a)
            test=norm(y[outside])
            assert max(err,eps,test)<1.e-9
            signed=np.dot(probe,(y*z).real)
            unsigned=np.sum(abs(probe*y*z))
            assert abs(signed)<=unsigned+1.e-9
            # Primitive of the difference with odd symmetry for the Gaussian case.
            u=rng.uniform(-T,T)
            primitive=lambda s:.5*(math.erf(s/(a*np.sqrt(2)))-math.erf(s/(b*np.sqrt(2))))
            zero=abs(primitive(u)+primitive(-u))
            yield (j,h,beta,T,k+1,a,b/a,eps,err,test,norm(a1*d),norm(y*z),
                   signed,unsigned,zero,abs(primitive(u)))

def joint():
    yield "case h beta T step mass mixedinfo individual gap witness bias pressure high low clipped symmetry".split()
    # Accumulate a common measured branch over the actual orbit.
    for j,h,beta,T in settings():
        H,Om,D,L,B,w,v,linear=system(h,beta)
        t=np.linspace(0,T,100)
        V=(np.exp(1j*t[:,None]*w)*(v@B))@B.T
        Y=((V-linear(V))@D.T).reshape(100,16,16)
        rho=Om@Om
        e,U=np.linalg.eigh(H)
        log=-beta*H-np.log(np.exp(-beta*e).sum())*np.eye(16)
        cumulative=np.zeros_like(rho)
        indiv=0.
        def cost(p):
            a=np.trace(p).real
            if a<1e-22: return 0.
            return -entropy(p)-np.trace(p@log).real-a*np.log(a)
        for z,A in enumerate(Y):
            p=A@dag(A)
            indiv+=cost(p)
            cumulative+=p
            q=cumulative/(z+1)
            weight=np.trace(q).real
            shared=cost(q)
            assert shared<=indiv/(z+1)+1.e-9
            assert shared>=-1.e-9
            radius=np.exp(1.2)*weight
            lam,Q=np.linalg.eigh(q-radius*rho)
            high=lam>0
            test=Q[:,high]@dag(Q[:,high])
            deficit=lam[high].sum()
            witness=np.trace(test@q).real
            bias=np.trace(test@rho).real
            err=abs(deficit-witness+radius*bias)
            assert err<1.e-10
            # Imaginary parts vanish in the time-reversed mixture. Entropy
            # of mixing cannot increase by more than mass times log two.
            mixed=q.real
            gap=shared-cost(mixed)
            assert -1e-9<=gap<=weight*np.log(2)+1.e-9
            yield (j,h,beta,T,z+1,weight,shared,indiv/(z+1),indiv/(z+1)-shared,
                   witness,bias,deficit,high.sum(),gap,err,norm(mixed-mixed.T))

def balance():
    yield "case h beta T step edge amplitude start end change exact absSum mismatch telescoping wrongsign optimum".split()
    nodes,weights=np.polynomial.legendre.leggauss(96)
    n=4
    for j,h,beta,T in settings():
        ops,J,fields=chain(n,2.5,h)
        H=sum(J.values())+sum(fields)
        Om=gibbs(H,beta)
        e,U=np.linalg.eigh(H.real)
        M=np.kron(U,U)
        w=(e[:,None]-e).ravel()
        x=(U.T@(1j*ops[0][1]@Om)@U).ravel()
        cuts=[]
        for i in (2,3):
            C,err,_,_=projection(n,J,fields,range(i),beta,steps=48)
            cuts.append(M.T@(C@dag(C)).real@M)
        I0=np.eye(len(w))
        D=np.stack([cuts[0],cuts[1]-cuts[0],I0-cuts[1]])
        dD=D*(1j*(w[None,:]-w[:,None]))
        src=np.array(cuts)*(1j*(w[None,:]-w[:,None]))
        ts=np.concatenate(([0],T*.5*(1+nodes),[T]))
        X0=np.exp(1j*ts[:,None]*w)*x
        ph=np.exp(1j*(T-ts[:,None])*w)
        def evol(m):
            return (X0@m.transpose(0,2,1))*ph[None,:,:]
        A=evol(D)
        Y=evol(dD)
        C=evol(src)
        z0=norm(Y-np.stack([C[0],C[1]-C[0],-C[1]]))
        assert z0<1e-9
        # Real receiver basis leading to a family of purely imaginary forms.
        rng=np.random.default_rng(j+77513)
        vec=np.stack([(M.T@(1j*Q[1]@Om).real.ravel()) for Q in ops])
        F=np.linalg.qr(vec.T)[0]
        E=F.shape[1]
        Q=(A@F).transpose(1,0,2).reshape(len(ts),-1)
        G=(Y@F).transpose(1,0,2).reshape(len(ts),-1)
        P=(C@F).transpose(1,0,2)
        def den(v): return np.outer(v,v.conj())
        B=(den(Q[-1])-den(Q[0])).imag
        a=rng.normal(size=len(B));a/=norm(a)
        best=0.
        for z in range(100):
            if z%10==0:
                a=rng.normal(size=len(B))
                a/=norm(a)
            b=B@a
            b/=norm(b)
            a=-B@b
            a/=norm(a)
            K=1j*(np.outer(b,a)-np.outer(a,b))
            test0=Q@K.T
            score=np.einsum("ti,ti->t",test0.conj(),Q).real
            obs=test0.reshape(len(ts),3,E)
            flux=(2*np.einsum('tij,tij->ti',(obs[:,:2]-obs[:,1:]).conj(),P)).real
            naive=(2*np.einsum('tij,tij->ti',(obs[:,:2]+obs[:,1:]).conj(),P)).real
            top=flux.sum(axis=1)
            mismatch=norm(top-2*np.einsum("ti,ti->t",test0.conj(),G).real)
            integral=np.dot(weights,top[1:-1])*T/2
            err=abs(score[-1]-score[0]-integral)
            assert max(err,mismatch)<1e-8
            best=max(best,abs(score[-1]-score[0]))
            gross=np.dot(weights,abs(flux[1:-1]).sum(axis=1))*T/2
            yield (j,h,beta,T,z+1,z0,best,score[0],score[-1],score[-1]-score[0],
                   integral,gross,err,mismatch,norm(top-naive.sum(axis=1)),2*cnorm(B))

def persistent():
    yield "case h beta T step rank lag dual remix tail thermal ceiling leak markov projection".split()
    n=3
    m=2
    for j,h,beta,T in settings():
        ops,H,Om,e,W=data(n,h,beta)
        _,_,_,g,G=data(m,h,beta)
        g=beta*g+np.log(np.exp(-beta*g).sum())
        rng=np.random.default_rng(777000+j)
        U=np.kron(W,W)
        gap=(e[:,None]-e).ravel()
        weight=np.exp(-beta*e)
        weight/=weight.sum()
        rho=np.kron(weight,weight)
        hot=np.isin(np.arange(8),[0,7])
        a=(hot[:,None]|hot).ravel()
        sigma=.5
        window=np.exp(-.5*(gap/(1.+T/2))**2)
        O=U[a,:]*window
        vals,Q=np.linalg.eigh(O.T@O)
        idx=vals>=sigma**2
        basis=Q[:,idx]
        Pi=basis@basis.T
        assert idx.any() and not idx.all()
        leak=cnorm(O@(np.eye(len(gap))-Pi))
        thermal=np.dot(Pi.diagonal(),rho)
        ceiling=np.sum(U[a,:]**2@rho)/sigma**2
        assert leak<=sigma+1e-10 and thermal<=ceiling+1e-10
        def rand(r,s):
            return rng.normal(size=(r,s))+1j*rng.normal(size=(r,s))
        for step in range(1,101):
            lag=rng.uniform(-T,T,size=(1,3))
            ph=np.exp(1j*gap[:,None]*lag)
            coeff=rand(idx.sum(),3)
            coeff/=norm(coeff)
            Z=(basis@coeff)*ph.conj()
            B=O@basis@(coeff/vals[idx,None])
            assert norm(B)<=1/sigma+1e-10
            # An independent projector, shared by all columns.
            test=np.linalg.qr(rand(len(gap),step%27+1))[0]
            PZ=test@(dag(test)@Z)
            dual=abs(np.vdot(PZ,PZ)-np.vdot(B,O@(PZ*ph)))
            rot=np.linalg.qr(rand(3,3))[0]
            aligned=(Z*ph)@rot
            remix=norm(Pi@aligned-aligned)
            tail=norm(O@((np.eye(len(gap))-Pi)@(PZ*ph)))/norm(PZ)
            costs=[]
            for A in np.stack([reduced(z.reshape(8,8),m,n) for z in (U@Z).T]).sum(axis=0):
                C=G.T@A@G
                D=-entropy(C)+np.dot(C.diagonal().real,g)
                mass=0.
                for v in np.unique(np.floor(g)):
                    k=np.where(np.floor(g)==v)[0]
                    s=np.linalg.eigvalsh(C[np.ix_(k,k)]).clip(0)
                    mass+=s@np.ceil(np.maximum(0,np.log(np.maximum(s,1.e-100))+v+1))
                costs.append(mass-D)
            residual=norm((O.T@B)*ph.conj()-Z)
            assert max(dual,remix,residual)<1e-9 and tail<=sigma+1e-10 and max(costs)<=2+1/np.e+1e-10
            yield (j,h,beta,T,step,idx.sum(),lag[0,0],dual,remix,tail,thermal,ceiling,leak,max(costs),residual)

def delayed():
    yield "case h beta T step lag full emitted gross ratio endpoint quad wrong clock".split()
    # Project the earlier nonlinear remainder and integrate its exact forcing
    # with signed variable delays in the true energy basis.
    a,b=np.polynomial.legendre.leggauss(64)
    for j,h,beta,T in settings():
        H,Om,D,L,B,w,v,lin=system(h,beta)
        start=v@B
        # Use the real orthogonal projection on complex matrix vectors.
        # The Y-ending columns are real, the Z-ending ones imaginary.
        ops,_,_=chain(4,2.5,h)
        prefix=np.eye(16)
        strings=[]
        for x,y,z0 in ops:
            strings.extend([1j*prefix@y@Om,1j*prefix@z0@Om])
            prefix=prefix@x
        basis=np.stack(strings).reshape(8,-1)@B
        assert norm((basis@dag(basis)).real-np.eye(8))<1e-10
        select=np.isin(np.arange(16)//2,[0,7])
        event=(select[:,None]|select).ravel()
        rec=(D@B)[event]
        qend=start*np.exp(1j*T*w)
        def part(x): return (x@dag(basis)).real@basis
        assert norm(part(qend)-lin(qend@B.T)@B)<1e-10
        def out(x): return x@rec.T
        for z,u in enumerate(T*np.linspace(-1.,1.,100)):
            early=start*np.exp(1j*(T-u)*w)
            de=np.exp(1j*u*w)
            x=part(early)*de-part(qend)
            end=(qend-part(qend))-(early-part(early))*de
            delays=u*(1.-a)*.5
            shift=np.exp(1j*delays[:,None]*w)
            Y=qend*shift.conj()
            force=part(Y)*(1j*w)-part(Y*(1j*w))
            hot=out(shift*force)
            val=(u*.5*b)@hot
            gross=np.dot(abs(u)*.5*b,norm(hot,axis=1))
            mismatch=norm(out(end)-out(x))
            check=norm(val-out(x))
            alt=norm((u*.5*b)@out(shift.conj()*force)-out(x))
            act=norm(val)
            assert max(check,mismatch)<1e-8 and act<=gross+1e-10
            clock=norm((qend-(early-part(early))*de)-part(early)*de)
            assert clock<1e-8
            yield (j,h,beta,T,z+1,u,norm(end),act,gross,act/gross,mismatch,check,alt,clock)

def splitting():
    yield "case h beta T step factor left excess discarded order join slack bound mixing importance".split()
    for j,h,beta,T in settings():
        H,Om,D,L,B,w,v,lin=system(h,beta)
        t=np.linspace(0,T,19)
        u=.7*T*np.sin(t+beta)
        Y=(np.exp(1j*(t-u)[:,None]*w)*(v@B))@B.T
        R=((Y-lin(Y))@D.T).reshape(len(t),16,16)/np.sqrt(len(t))
        gamma=Om@Om
        e=np.linalg.eigvalsh(H)
        log=-beta*H-np.log(np.exp(-beta*e).sum())*np.eye(16)
        for k,b0 in enumerate(np.geomspace(1.02,100.,100)):
            X=np.concatenate(R if k%2==0 else R.conj().transpose(0,2,1),axis=1)
            q=X@dag(X)
            p=np.trace(q).real
            W=b0*p*gamma
            vals,U=np.linalg.eigh(q-W)
            cut=(U*vals.clip(0))@dag(U)
            hi=vals.clip(0).sum()
            # Douglas split via the minimum norm right inverse of the bracket.
            Z=np.linalg.solve(W+cut,X)
            cheap=W@Z
            rest=cut@Z
            error=norm(rest)**2
            join=norm(cheap+rest-X)
            order=np.linalg.eigvalsh(cheap@dag(cheap)-W)[-1]
            cost=-entropy(q)-np.trace(log@q).real-p*np.log(p)
            bound=cost+p*np.log(2)-hi*np.log(b0)
            mixed=norm(cut@gamma-gamma@cut)
            assert min(hi-error,-order,bound)>-1e-8 and join<1e-8
            yield (j,h,beta,T,k+1,b0,k%2,hi,error,order,join,hi-error,bound,mixed,p)

def imaginary():
    yield "case h beta T step eta value optimum deficit plus minus hilbert predicted slack analytic magnitude".split()
    n=5
    for j,h,beta,T in settings():
        ops,H,Om,e,U=data(n,h,beta)
        prefix=np.eye(2**n)
        L=[]
        for x,y,z in ops:
            L.extend([prefix@y,prefix@z])
            prefix=prefix@x
        F=(U.T@np.stack(L)@U).reshape(2*n,-1)
        gap=(e[:,None]-e).ravel()
        log=-beta*e-np.log(np.exp(-beta*e).sum())
        eta=.015+.003*T
        s=eta/(1-2*eta)
        L0=((F*np.exp(np.tile(log,len(e))*.5)) * np.exp(s*beta*gap))
        G=L0.conj()@L0.T
        top=np.linalg.eigvalsh(G)[-1]
        rng=np.random.default_rng(j+779100)
        c=rng.normal(size=len(F))+1j*rng.normal(size=len(F))
        def schatten(A):
            return norm(np.linalg.svd(A,compute_uv=False),1/(.5-eta))
        for i in range(100):
            c=G@c
            c/=norm(c)
            B=(c@F).reshape(len(e),-1)
            X=B*np.exp(log*.5)
            left=schatten(np.exp(-eta*log[:,None])*X)
            right=schatten(np.exp(-eta*log[:,None])*dag(X))
            y=norm(c@L0)
            pred=cnorm(B)**(2*eta)*y**(1-2*eta)
            alt=(np.exp(-s*log[:,None])*B)*np.exp((s+.5)*log)
            diff=norm((c@L0).reshape(len(e),-1)-alt)
            assert diff<1.e-9 and y*y<=top+1e-9 and cnorm(B)<=np.sqrt(2)+1e-9
            assert max(left-pred,right-cnorm(B))<1e-9
            yield (j,h,beta,T,i+1,eta,y*y,top,top-y*y,left,right,norm(X),pred,pred-left,diff,cnorm(B))

def tags():
    yield "case h beta T step time square orth tagmass soft remainder miss penalty order involution gram".split()
    # A finite check of the nonlocal initialization and the common effect.
    # No coarse scale limit is simulated.
    n=5
    for j,h,beta,T in settings():
        ops,H,Om,e,U=data(n,h,beta)
        _,_,_,_,P=data(2,h,beta)
        A=np.stack([np.kron(P[:,q:q+1]@P[:,q:q+1].T,np.eye(8)) for q in range(4)])
        prefix=np.eye(32)
        G=[]
        for x,y,z in ops[2:]:
            G.extend([prefix@y,prefix@z])
            prefix=prefix@x
        G=np.stack(G)
        O=A@G[[0,2,4,5]]
        V=O.sum(axis=0)
        invol=norm(V@V-np.eye(32))+norm(V-dag(V))+abs(np.trace(V))
        assert invol<1e-9
        g=(1j*G@Om).reshape(6,-1)
        tag=np.stack([U.T@q@U for q in A])
        start=U.T@(1j*O@Om)@U
        rho=U.T@(Om@Om)@U
        w=e[:,None]-e
        shift=lambda t: np.exp(1j*t*w)
        grid=np.linspace(-T,T,11)
        array=np.array([tag*shift(t) for t in grid])
        S=array.sum(axis=0)
        eye=np.eye(32)
        F=eye-np.linalg.inv(eye+S)
        minimum=min(np.linalg.eigvalsh(F-.5*s).min() for s in array)
        penalty=np.array([np.trace(a@rho).real for a in F])
        p=norm(start,axis=(1,2))**2
        assert minimum>=-1e-10 and max(penalty-11*p)<1e-9
        for i,t in enumerate(np.linspace(-T,T,100)):
            E=tag*shift(t)
            Z0=start*shift(t)
            Z=Z0.sum(axis=0)
            y=(U@Z@U.T).ravel()
            r=y-(y@dag(g)).real@g
            orth=norm((r@dag(g)).real)
            square=norm(dag(Z)@Z-rho)
            gram=norm(Z0-E@Z)
            mass=np.vdot(Z0,F@Z0).real
            delta=max(cnorm(d) for d in E-array[abs(grid-t).argmin()])
            assert mass>=.5*(1-delta)-1e-9 and max(orth,square,gram)<1e-9
            yield (j,h,beta,T,i+1,t,square,orth,p.max(),mass,norm(r)**2,delta,
                   np.dot(p,penalty),minimum,invol,gram)


def summary(record):
    import csv
    measures="balance.mismatch balance.wrongsign band.kernel delayed.quad delayed.wrong delayed.ratio evolution.nonlinear imaginary.analytic imaginary.slack joint.gap persistent.remix phases.undo source.bulk source.centered splitting.join tags.gram thermal.extrapolate".split()
    minimum={"delayed.ratio","imaginary.slack"}
    root=Path(__file__).resolve().parents[1]
    stats=[]
    fields=["step"]
    for key in measures:
        table,column=key.split(".")
        a=np.genfromtxt(root/"records"/(table+".csv"),delimiter=",",names=True)
        assert len(a)==10000 and len(set(zip(a["case"],a["step"])))==10000
        outputs=[]
        for i in range(1,101):
            mask=a["step"]==i
            assert set(a["case"][mask])==set(range(100))
            outputs.append((min if key in minimum else max)(abs(a[column][mask])))
        fields.append(("min_" if key in minimum else "max_")+key.replace(".","_"))
        stats.append(outputs)
    data=np.array([np.arange(1,101)]+stats).T
    path=root/"iteration-summary.csv"
    if record:
        with path.open("w",encoding="ascii",newline="") as f:
            c=csv.writer(f,lineterminator="\n")
            c.writerow(fields)
            c.writerows([[format(x,".13g") for x in row] for row in data])
    assert path.read_text().splitlines()[0]==",".join(fields)
    np.testing.assert_array_equal(data,np.loadtxt(path,delimiter=",",skiprows=1))
    print("Checked 100 indexed rounds across 12 tables.")

if __name__=="__main__":
    t=argparse.ArgumentParser(description=__doc__)
    t.add_argument("--record",action="store_true")
    args=t.parse_args()
    for f in [tags,imaginary,delayed,splitting,persistent,joint,balance,thermal,evolution,phases,source,band]:
        store(f.__name__,f(),args.record)
    summary(args.record)
