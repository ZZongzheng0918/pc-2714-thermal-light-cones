"""Independent small-system diagnostics for note 62."""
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




def tree():
    yield ["field","beta","time","translation","mass_error","tree_gap","orthogonality","split_error","transfer_slack"]
    n=4
    for h in (.42,1.1):
        ops,J,fields=chain(n,2.5,h)
        H=sum(J.values())+sum(fields)
        for beta in (.35,.86):
            O=gibbs(H,beta)
            P=[np.zeros((256,256))]
            for i in range(1,4):
                u,_=projection(n,J,fields,range(i),beta)
                P.append(u@dag(u))
            P.append(np.eye(256))
            weights=np.arange(7,3,-1,dtype=float)**-2.5
            weights/=weights.sum()
            S=sum(w*o[2] for w,o in zip(weights,ops))
            A=np.kron(S,np.eye(16))
            E=dag(A)@A
            comm=[norm(R@E-E@R) for R in P]
            for time in (0.,.4,2.2,11.):
                U=unitary(H,time)
                x=(U@ops[0][0]@dag(U)@O).ravel()
                for q in range(4):
                    leaves=[]
                    ortho=[]
                    slack=[]
                    def visit(l,a,d,v):
                        if a==l+1:
                            leaves.append((l,v))
                            return
                        nd=d//2
                        k=((l+q)//nd+1)*nd-q
                        if k>=a:
                            visit(l,a,nd,v)
                            return
                        v0=P[k]@v
                        v1=v-v0
                        ortho.append(abs(np.vdot(v0,v1)))
                        change=norm(A@v)**2-norm(A@v0)**2-norm(A@v1)**2
                        slack.append(2*comm[k]*norm(v)**2-abs(change))
                        visit(l,k,nd,v0)
                        visit(k,a,nd,v1)
                    visit(0,n,8,x)
                    assert [z for z,_ in leaves]==list(range(n))
                    mass=abs(sum(norm(v)**2 for _,v in leaves)-norm(x)**2)
                    gap=sum(norm(v-(P[z+1]-P[z])@x)**2 for z,v in leaves)
                    split=norm(sum(v for _,v in leaves)-x)
                    assert mass<1e-10 and max(ortho)<1e-10 and split<1e-11 and min(slack)>-1e-10
                    yield [h,beta,time,q,mass,gap,max(ortho),split,min(slack)]

def modular():
    yield ["field","beta","probe","gibbs","commutator","left_right","response","gibbs_ratio"]
    for h in (.31,.74,1.5):
        ops,J,fields=chain(4,2.5,h)
        H=sum(J.values())+sum(fields)
        E,U=np.linalg.eigh(H)
        S=sum((7-i)**-2.5*z for i,(_,_,z) in enumerate(ops))
        S/=max(abs(np.linalg.eigvalsh(S)))
        for beta in (.1,.75,1.4):
            O=gibbs(H,beta)
            F=U@(np.tanh(beta*(E[:,None]-E)/4)*(dag(U)@S@U))@dag(U)
            delta=lambda Y:(S-F)@Y-Y@(S+F)
            err=norm(delta(O))
            assert err<2e-12
            for j in range(4):
                A=[ops[0][0],ops[2][2],ops[1][1],unitary(H,.77)][j]
                Y=A@O
                comm=norm(delta(Y)-((S-F)@A-A@(S-F))@O)
                alt=norm(delta(Y)-(S@Y-Y@S-F@Y-Y@F))
                assert max(comm,alt)<2e-12
                yield [h,beta,j,err,comm,alt,norm(delta(Y)),norm(S@O-O@S)]

def cancellation():
    yield ["field","beta","probe","T","difference","formula_error","scaled_difference","derivative_bound"]
    for h in (.48,.96):
        ops,J,fields=chain(3,2.5,h)
        H=sum(J.values())+sum(fields)
        E,U=np.linalg.eigh(H)
        x=(E[:,None]-E).reshape(-1)
        S=(dag(U)@ops[1][2]@U).reshape(-1)
        for beta in (.22,1.03):
            O=dag(U)@gibbs(H,beta)@U
            B=dag(U)@sum(z for _,_,z in ops)@U/np.sqrt(3.)
            l=(B@O).reshape(-1)
            r=(O@B).reshape(-1)
            tx=np.tanh(.25*beta*x)
            for probe in range(3):
                Y=dag(U)@ops[1][probe]@U@O
                # Entrywise sender matrix units followed by either multiplication.
                units=np.eye(64).reshape(64,8,8)
                L=(units@Y).reshape(64,64)*S[:,None]
                R=(Y@units).reshape(64,64)*S[:,None]
                for T in (.24,.9,2.5,12.,70.):
                    W=np.exp(-.5*(T*(x[:,None]+x))**2)
                    bare=L.T@(W*l)-R.T@(W*r)
                    obs=((1-tx[:,None])*L-(1+tx[:,None])*R).T@(W*(l+r))/2
                    predicted=(L+R).T@(W*(tx[:,None]+tx)*(l+r))/2
                    err=norm(bare-obs-predicted)
                    # Independent envelope from the Lipschitz constant of tanh.
                    bound=beta/(8*T*np.sqrt(np.e))*norm(abs(L+R).sum(0))*norm(l+r)
                    assert err<2e-11 and norm(bare-obs)<=bound+1e-11
                    yield [h,beta,probe,T,norm(bare-obs),err,T*norm(bare-obs),bound]

def relative():
    yield ["beta","time","probe","side","marginal","conditional","information","residual"]
    def tr(r,a,b,first):
        u=r.reshape(a,b,a,b)
        return np.trace(u,axis1=0,axis2=2) if first else np.trace(u,axis1=1,axis2=3)
    def D(r,s):
        w,v=np.linalg.eigh(s)
        y=np.linalg.eigvalsh(r)
        ent=np.maximum(y,0)@np.log(np.maximum(y,1e-15))
        return ent-np.diag(dag(v)@r@v).real@np.log(np.maximum(w,1e-15))
    ops,J,fields=chain(4,2.5,.57)
    H=sum(fields)+sum(J.values())
    _,ja,fa=chain(2,2.5,.57)
    for beta in (.3,.8,1.2):
        O=gibbs(H,beta)
        Z0=gibbs(sum(ja.values())+sum(fa),beta)
        for t in (0.,.23,1.2,3.):
            U=unitary(H,t)
            for j in range(3):
                v=U@ops[0][j]@dag(U)@O
                for side,W in enumerate((v,dag(v))):
                    ab=tr(W@dag(W),8,2,False)
                    a,b=tr(ab,4,2,False),tr(ab,4,2,True)
                    marg=D(a,Z0@Z0)
                    cond=D(ab,np.kron(Z0@Z0,b))
                    mi=D(ab,np.kron(a,b))
                    resid=abs(marg+mi-cond)
                    assert min(marg,mi,cond)>-1e-11 and resid<1e-10
                    yield [beta,t,j,side,marg,cond,mi,resid]

def selection():
    yield ["seed","widths","v","cap","total","lost","bound","kept","allocation_error","large_labels","min_active"]
    for seed in range(9):
        for levels in (8,16,32,64):
            rng=np.random.default_rng(seed)
            N=160
            p=rng.lognormal(0,1,N)
            p/=p.sum()
            m=rng.random((levels,N))
            H=m@p
            b=rng.lognormal(0,1.2,levels)
            b/=b.sum()
            j=np.sqrt(b*H)*rng.uniform(.4,1.,levels)
            v=j.sum()
            for K in (1.,2.,5.):
                keep=v*j<=K*H
                lost=sum(j[~keep])
                bound=v*b[~keep].sum()/K
                assert lost<=bound+1e-12
                a=m[keep]*(j[keep]/H[keep])[:,None]
                amass=a.sum(0)
                err=abs(p@amass-j[keep].sum())
                large=amass>=.5*sum(j[keep])
                cnt=np.count_nonzero(a[:,large]>0,axis=0)
                assert err<1e-10 and np.all(a<=K/v+1e-11)
                assert np.all(cnt>=.5*j[keep].sum()*v/K-1e-11)
                assert p[large]@amass[large]>=.5*j[keep].sum()-1e-12
                yield [seed,levels,v,K,j.sum(),lost,bound,keep.sum(),err,large.sum(),cnt.min()]

def toy():
    yield ["M","N","time","unitary","derivative","current","error","bessel","min_ratio","max_ratio","site_error"]
    for M in range(2,7):
        D=2**M
        ds=[D*2**k for k in range(M)]
        N=12*ds[-1]
        center=np.pi*np.sqrt(D)/4
        start=np.zeros((N,M+1),complex)
        start[:,0]=N**(-.5)
        P=np.arange(N)[:,None]
        goal=start/np.sqrt(2.)
        goal[:,1:]=1j/np.sqrt(2.*N*M)
        def apply(x):
            y=np.empty_like(x)
            y[:,0]=x[:,1:].sum(axis=1)/np.sqrt(M*D)
            y[:,1:]=x[:,:1]/np.sqrt(M*D)
            for j,d in enumerate(ds,1):
                y[2*d:,j]+=x[:-2*d,0]/(4*d)
                y[:-2*d,0]+=x[2*d:,j]/(4*d)
            return y
        for u in (-.5,-.25,0.,.25,.5):
            t=center+u*D**.25
            z=start.copy()
            x=z.copy()
            for k in range(1,37):
                z=(1j*t/k)*apply(z)
                x+=z
            err=abs(norm(x)**2-1)
            vel=2*np.vdot(P*x,1j*apply(x)).real
            full=bessel=0.
            ratios=[]
            for j,d in enumerate(ds,1):
                values=(np.conj(x[2*d:,j])*1j*x[:-2*d,0]).real
                bessel+=norm(x[2*d:,j])**2
                full+=values.sum()
                ratios.extend(values.reshape(-1,d).sum(1)*np.sqrt(M)*N/d)
            residual=abs(vel-full)
            site=np.sqrt(N)*norm(x-goal,axis=1).max()
            upper=np.expm1(abs(t)/D)+abs(t-center)/np.sqrt(D)
            assert residual<1e-8 and err<1e-12 and bessel<1+1e-12
            assert min(ratios)>0 and site<upper+1e-11
            yield [M,N,t,err,vel,full,residual,bessel,min(ratios),max(ratios),site]

def shells():
    yield ["seed","size","row_bound","column_bound","cost","entropy","slack"]
    for seed in range(8):
        rng=np.random.default_rng(seed)
        for size in (16,32,64,128,256):
            k=np.arange(size)
            x=k[None,:]-k[:,None]
            L=2.**np.minimum(x,-1.5*x)
            E=np.minimum(1.,rng.lognormal(-1.,1,size))
            h=(L@np.sqrt(E))**2
            row=L.sum(1).max()
            col=L.sum(0).max()
            slack=row*col*E.sum()-h.sum()
            assert slack>=-1e-10 and max(row,col)<3
            yield [seed,size,row,col,h.sum(),E.sum(),slack]

def spatial():
    yield ["grid","count","offset","width","label","sources","min_gap","max_overlap"]
    for count in (4,5,6,7):
        ds=8**np.arange(count,dtype=int)
        N=20*ds[-1]
        for offset in (2,3):
            for seed in range(8):
                rng=np.random.default_rng(seed)
                q=rng.integers(0,ds[-1])
                x=rng.integers(N//3,N//2)
                l=(x+q)//ds*ds-q
                a=l+ds
                b=l+offset*ds
                e=b+ds
                assert np.all(l<=x) and np.all(x<a) and np.all(np.diff(l)<=0) and np.all(np.diff(a)>=0)
                gap=min(b[1:]-e[:-1])
                assert gap>=0
                yield [q,count,offset,ds[-1],x,len(ds),gap,max(0,-gap)]

def persistence():
    yield ["seed","channels","time_points","energy","jensen","weight_error","pulse","derivative","tangent_bound"]
    # Periodic finite analogue of translating the weight with different lags.
    n=1024
    grid=np.arange(n)*2*np.pi/n
    for seed in range(10):
        for channels in (8,16,32,64):
            rng=np.random.default_rng(seed)
            x=rng.normal(size=(channels,n))+.1
            x/=np.maximum(1.,np.sqrt((x*x).sum(0)))
            b=np.maximum(np.sin(grid),0)**4
            b/=b.sum()
            widths=2.**np.linspace(1,6,channels)
            r=np.minimum(np.arange(n),n-np.arange(n))
            g=np.exp(-.5*(r[None,:]/widths[:,None])**2)
            g/=g.sum(1)[:,None]
            conv=lambda a:np.fft.irfft(np.fft.rfft(a)*np.fft.rfft(g),n=n)
            z=conv(x)
            c=conv(b)
            energy=((z*z)@b).sum()
            upper=(x*x*c).sum()
            error=abs(upper-conv(x*x).sum(0)@b)
            slope=np.abs(z-np.roll(z,1,axis=1)).sum(0).max()
            tangent=np.abs(g-np.roll(g,1,axis=1)).sum()
            pulse=(z.sum(0)@b)/(1+np.sqrt(upper))
            assert error<1e-11 and energy<=upper+1e-11 and slope<=tangent+1e-11
            assert max(z.sum(0)/(1+norm(z,axis=0)))>=pulse-1e-12
            yield [seed,channels,n,energy,upper,error,pulse,slope,tangent]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for f in (tree,modular,cancellation,relative,selection,toy,shells,spatial,persistence):
        store(f.__name__,f(),args.save)
