"""Independent small-system diagnostics for note 61."""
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



def shifted():
    yield ["beta","probe","time","T","transport","map_identity","vector_identity","shift_cost","spectral_bound"]
    n=4
    ops,J,fields=chain(n,2.5,.8)
    H=sum(fields)+sum(J.values())
    E,U=np.linalg.eigh(H)
    basis=np.kron(U,U.conj())
    y=(E[:,None]-E[None,:]).ravel()
    diff=y[None,:]-y[:,None]
    step=np.exp(1j*y)
    for beta in (.27,.84):
        O=gibbs(H,beta)
        pr=[]
        errors=[]
        for i in range(1,4):
            V,err=projection(n,J,fields,range(i),beta)
            pr.append(dag(basis)@V@dag(V)@basis)
            errors.append(err)
        A=2*(pr[2]-pr[1])@(step[:,None]*pr[0])
        C=2*(pr[2]-pr[1])@(step.conj()[:,None]*pr[0])
        R=step.conj()[:,None]*A-C*step[None,:]
        F=step.conj()[:,None]*A
        G=step[:,None]*C
        ident=norm(R-(F-G*np.exp(1j*diff)))
        for probe in (0,1,2):
            x=dag(basis)@(ops[0][probe]@O).ravel()
            for t in (0.,.6,11.):
                a=x*np.exp(1j*t*y)
                for T in (.35,1.,5.,25.):
                    g=np.exp(-.5*(T*diff)**2)
                    expected=(g*F)@a-step.conj()*((g*G)@(step*a))
                    err=norm((g*R)@a-expected)
                    c=norm((g*R)@a-(g*(F-G))@a)
                    bound=norm(G)*norm(a)/(T*np.sqrt(np.e))
                    assert ident<1e-10 and err<1e-10 and c<=bound+1e-11
                    yield [beta,probe,t,T,max(errors),ident,err,c,bound]

def senders():
    yield ["beta","T","field","threshold","frequency","thermal_mass","score","strong","low","sum_error","triangle_margin"]
    for h in (.4,1.3):
        ops,J,fields=chain(4,2.5,h)
        H=sum(fields)+sum(J.values())
        E,U=np.linalg.eigh(H)
        S=sum((6-i)**-2.5*ops[i][2] for i in range(3))
        S/=max(abs(np.diag(S)))
        delta=E[:,None]-E[None,:]
        for beta in (.25,1.1):
            O=gibbs(H,beta)
            V=projection(4,J,fields,range(3),beta)[0]
            W=(V@(dag(V)@(unitary(H,1.7)@ops[0][1]@unitary(H,-1.7)@O).ravel())).reshape(H.shape)
            W=dag(U)@W@U
            for z in (.14,.56,.91):
                gate=np.diag((abs(np.diag(S))>z).astype(float))
                mass=np.trace(gate@O@O).real
                for T in (1.,8.):
                    for nu in (-.4,0.,.7):
                        def score(M):
                            B=dag(U)@M@U*np.exp(-.5*T*T*(nu+delta)**2)
                            return B@W-np.exp(-beta*nu/2)*W@B
                        full=score(S)
                        hot=score(S@gate)
                        low=score(S-S@gate)
                        err=norm(full-hot-low)
                        margin=norm(low)-abs(norm(hot)-norm(full))
                        assert 0<=mass<=1+1e-12 and err<1e-12 and margin>=-1e-12
                        yield [beta,T,h,z,nu,mass,norm(full),norm(hot),norm(low),err,margin]

def sampling():
    yield ["seed","T","peak","fourier_integral","input_energy","quotient","reflected_mass"]
    for seed in range(6):
        rng=np.random.default_rng(421+seed)
        plus=rng.uniform(.01,4,40)
        nu=np.r_[-plus,plus]
        mu=rng.uniform(0,1,40)
        weights=np.r_[mu*np.exp(-plus*.8),mu]
        sym=weights*(1+np.exp(-nu*.8))
        assert np.max(abs(sym[:40]-sym[40:]))<1e-12
        freq=rng.uniform(-3,3,19)
        vec=rng.normal(size=(19,6))+1j*rng.normal(size=(19,6))
        for T in (.4,2.,10.,50.,250.):
            peak=max(sym[(nu>=u)&(nu<=u+2/T)].sum() for u in nu)
            obs=np.exp(-.5*T**2*(nu[:,None]+freq)**2)@vec
            value=np.dot(weights,norm(obs,axis=1)**2)
            gauss=np.exp(-.5*T**2*(freq[:,None]-freq[None,:])**2)
            energy=np.vdot(vec,gauss@vec).real
            ratio=value/(peak*energy)
            assert 0<=ratio<=4
            yield [seed,T,peak,value,energy,ratio,sym.sum()]

def independent():
    yield ["widths","seed","max_column","sum_norm","diagonal","cross_error","four_class_bound","slack"]
    for n in (8,16,32,64):
        for seed in range(6):
            rng=np.random.default_rng(seed*100+n)
            # Independent time phases and convolution for each output column.
            base=rng.normal(size=(2*n,n))+1j*rng.normal(size=(2*n,n))
            q=np.linalg.qr(base)[0]
            v=q+.01*base/np.sqrt(n)
            lag=rng.normal(size=n)
            w=np.linspace(.3,5.,n)
            col=v*(np.exp(1j*w*lag)*np.exp(-.5*(w/4)**2))
            z=np.exp(2j*np.pi*rng.random(n))
            gram=dag(col)@col
            off=np.arange(n)[:,None]-np.arange(n)
            err=abs(gram[(off%4==0)&(off!=0)]).sum()
            diagonal=np.trace(gram).real
            s=norm(col@z)
            upper=2*np.sqrt(diagonal+err)
            assert s<=upper+1e-12
            yield [n,seed,max(norm(col,axis=0)),s,diagonal,err,upper,upper-s]

def grouping():
    yield ["p","end_log2_J","old","new","total_power","active_groups","duality_error"]
    # B_1=16, gamma=.5. log2 of the first four B_i is 4, 8, 128, 2^127.
    for p in (.9,1.,1.1,1.5,2.,2.5,3.):
        for end in (8,16,32,128,512,2048,8192,65536):
            j=np.arange(4,end,dtype=float)
            k=j**(-p/2)
            chunks=[k[(j>=a)&(j<b)] for a,b in [(4,8),(8,128),(128,2.**127)] if a<end]
            new=sum(norm(x) for x in chunks)
            dual=sum(np.dot(x,x/norm(x)) for x in chunks)
            err=abs(new-dual)
            old=k.sum()
            assert norm(k)<=new+1e-9 and new<=old+1e-9 and err<1e-9
            yield [p,end,old,new,np.dot(k,k),len(chunks),err]

def budget():
    yield ["log2_J","peak","cutoff","ratio","q_z_squared","min_exponent","light_mass_bound"]
    for j in (4,5,6,8,10,14,18,24):
        J=2.**j
        theta=1/(J*np.log(J)*np.log(np.log(J))**1.5)
        for q in (0.,1e-9,1e-5,.002,.1,1.,2.):
            ratio=1. if q==0. else min(1.,theta/q)
            # log2(d z^2) at d=2^J, computed without forming d.
            lower=J+np.log2(ratio)
            assert q*ratio<=theta*(1+1e-12) and lower>0
            yield [j,q,theta,ratio,q*ratio,lower,4*theta]

def masses():
    yield ["seed","c","N","threshold","weight","tail_integral","tail_bound","discarded","removed_bound"]
    for seed in range(5):
        rng=np.random.default_rng(165+seed)
        for c in (.2,.8):
            for N in (16,64,256,1024,4096):
                for theta in (.02,.15,.55):
                    w=np.exp(-rng.uniform(.1,50.))
                    x=min(-np.log(w)/(c*N),1.)
                    exact=w*x+(np.exp(-c*N*x)-np.exp(-c*N))/(c*N)
                    upper=w*min(1.,(1.-np.log(w))/(c*N))
                    hot=np.exp(-c*N*theta)
                    removed=min(w,hot) if w>np.exp(-.5*c*N*theta) else 0.
                    bound=w*np.exp(-.5*c*N*theta)
                    assert exact<=upper+1e-14 and removed<=bound+1e-14
                    yield [seed,c,N,theta,w,exact,upper,removed,bound]

def minimum():
    yield ["seed","K","mass","center","candidate","flat_error","upper_violation","first_variation"]
    from scipy.optimize import minimize
    for seed in range(7):
        rng=np.random.default_rng(177+seed)
        xs=rng.normal(size=(5,9))*.02
        xs[:,0]=1.+np.linspace(.015,-.015,5)
        for K in (2.,4.,8.,16.):
            a=(K-1)/2
            pts=((1+a)*xs[:,None,:]-a*xs[None,:,:]).reshape(-1,9)
            sol=minimize(lambda x:.5*norm(x@pts)**2,np.ones(25)/25,
                jac=lambda x:pts@(x@pts),method="SLSQP",bounds=[(0.,1.)]*25,
                constraints={"type":"eq","fun":lambda x:x.sum()-1,"jac":lambda x:np.ones(25)},
                options={"ftol":1e-14,"maxiter":1800})
            assert sol.success
            y=sol.x@pts
            obs=xs@y
            m=y@y
            xhat=np.exp(-np.arange(-2,3.)**2*.5)@xs/np.exp(-np.arange(-2,3.)**2*.5).sum()
            gap=m-min(pts@y)
            err=abs(obs[0]-y@xhat)
            bad=obs[0]-xhat@xhat-(min(obs)-m)/a
            assert gap<5e-6 and bad<5e-6 and m<=obs[0]+5e-6
            yield [seed,K,m,obs[0],xhat@xhat,err,max(bad,0.),abs(gap)]

def balance():
    yield ["p","log_T","central_mass","gaussian_integral","balance_error","ratio"]
    for p in (1.,1.25,1.5,2.,2.5):
        # Integrate with respect to log inverse frequency; include the unresolved
        # mass at u >= log(T)+42 analytically so that no huge T is needed.
        from scipy.integrate import quad
        mass=lambda u:1./(u*np.log(u)**p)
        for L in (12.,18.,30.,60.,120.,240.,1000.):
            f=lambda u:np.exp(-np.exp(2*(L-u)))*mass(u)*(1+p/np.log(u))/u
            v=mass(L+42)+quad(f,max(10,L-6),L+42,epsabs=1e-15,points=[L])[0]
            nu=np.exp(-np.arange(10.,40.))
            w=mass(np.arange(10.,40.))
            mu=w/(1+np.exp(-.7*nu))
            err=max(abs(mu*(1+np.exp(-.7*nu))-w))
            assert err<1e-12 and np.exp(-1)*mass(L)<=v<=2*mass(L)
            yield [p,L,mass(L),v,err,v/mass(L)]

def gridcore():
    yield ["d","cell","positions","min_gamma","bad_fraction","max_split","guarantee"]
    for j in range(6,13):
        d=2**j
        a=np.arange(1,d+1)
        ok=(a>=np.sqrt(d)) & (d-a>=np.sqrt(d))
        for m in (1,2,4,8):
            cs=np.arange(9*d//4,11*d//4,m)
            guarantee=1-2/np.sqrt(d)-m/d
            minimum=2.
            max_split=0.
            for c in cs:
                left=(a+d<=c)&(c+m<=a+2*d)
                right=(a+2*d<=c)&(c+m<=a+3*d)
                split=(a+2*d>c)&(a+2*d<c+m)
                assert np.all(left.astype(int)+right+split==1)
                minimum=min(minimum,np.mean(ok*(2*left+right)))
                max_split=max(max_split,np.mean(split))
            assert minimum>=guarantee-1e-13 and minimum>=.5 and max_split<=m/d
            yield [d,m,len(cs),minimum,np.mean(~ok),max_split,guarantee]

def cells():
    yield ["beta","field","seed","transport","gram_error","overlap","gap_sum","young_slack"]
    for beta in (.25,.67,1.):
        for h in (.3,.9):
            n=4
            ops,J,fields=chain(n,2.5,h)
            P=[]
            errors=[]
            for i in range(1,4):
                v,err=projection(n,J,fields,range(i),beta)
                P.append(v@dag(v))
                errors.append(err)
            L=P[1]-P[0]
            M=P[2]-P[1]
            z=L@M
            terms=[P[1]@P[2]-P[1],P[1]@P[1]-P[1],P[0]@P[2]-P[0],P[0]@P[1]-P[0]]
            gap=sum(norm(r) for r in terms)
            gram=norm(z-(terms[0]-terms[1]-terms[2]+terms[3]))
            assert gram<1e-10 and norm(z)<=gap+1e-10
            for seed in range(6):
                rng=np.random.default_rng(seed)
                x,y=rng.normal(size=(2,256))+1j*rng.normal(size=(2,256))
                x,y=x/norm(x),y/norm(y)
                A,B=L@x,M@y
                diff=norm(A+B)**2-norm(A)**2-norm(B)**2
                slack=gap*(norm(x)**2+norm(y)**2)-abs(diff)
                assert slack>=-1e-10 and abs(diff-2*np.vdot(x,z@y).real)<1e-10
                yield [beta,h,seed,max(errors),gram,norm(z),gap,slack]

def packing():
    yield ["beta","field","time","probe","total","brute_error","min_slack","negative_increment"]
    n=4
    for h in (.46,.95):
        ops,J,fields=chain(n,2.5,h)
        H=sum(J.values())+sum(fields)
        for beta in (.4,.9):
            O=gibbs(H,beta)
            P=[np.zeros((256,256))]
            for i in range(1,4):
                v,_=projection(n,J,fields,range(i),beta)
                P.append(v@dag(v))
            P.append(np.eye(256))
            for t in (0.,.75,2.25,5.):
                U=unitary(H,t)
                for op in (0,1,2):
                    x=(U@ops[0][op]@dag(U)@O).ravel()
                    y=[a@x for a in P]
                    w={(l,r):norm(y[r]-y[l])**2+norm(P[r]@(x-y[l]))**2
                       for r in range(1,n+1) for l in range(r)}
                    F=[0.]
                    for r in range(1,n+1):
                        F.append(max([F[-1]]+[F[l]+w[l,r] for l in range(r)]))
                    # Enumeration independent of the recurrence, including gaps.
                    best=0.
                    for mask in range(1<<len(w)):
                        A=[k for i,k in enumerate(w) if mask>>i&1]
                        if all(a[1]<=b[0] for a,b in zip(A,A[1:])):
                            best=max(best,sum(w[k] for k in A))
                    slack=min(F[r]-F[l]-q for (l,r),q in w.items())
                    err=abs(F[-1]-best)
                    neg=max(0.,-min(np.diff(F)))
                    assert err<1e-11 and neg<1e-11 and slack>=-1e-11
                    yield [beta,h,t,op,F[-1],err,slack,neg]

def allocation():
    yield ["seed","translation","threshold","rows","active","cells","charge","error","min_discard_margin","max_density"]
    n=4096
    # Synthetic interval masses and phases with a known row amplitude bound.
    for seed in range(8):
        for xi in (.004,.023,.06,.1):
            rng=np.random.default_rng(seed)
            pi=rng.lognormal(0,1.1,n)
            pi/=pi.sum()
            q=rng.integers(0,512)
            total=0.
            count=active=hits=0
            gap=10.
            A=np.zeros((4,n))
            for d in (16,32,64,128,256,512):
                m=2 if d<128 else 4
                f=m/d
                G=np.zeros_like(A)
                rows=0.
                keep=0.
                B=0.
                for p in (2,3):
                    for k in range(q//d,(n-1+q)//d+1):
                        l=max(k*d-q,0)
                        a=(k+1)*d-q
                        b,e=(k+p)*d-q,(k+p+1)*d-q
                        if e>n-1:
                            continue
                        count+=1
                        I=pi[l:a].sum()
                        w=I*rng.uniform(.1,1.)
                        c=np.arange((-(-b//m))*m,e-m+1,m)
                        mass=pi[c[:,None]+np.arange(m)].sum(1)
                        t=mass*rng.uniform(.15,1.,len(c))
                        j=np.sqrt(f*w*t)*np.cos(rng.normal(rng.uniform(-1.6,1.6),.8,len(c)))
                        r=j/(f*I+mass)
                        B+=I+mass.sum()
                        rows+=j.sum()
                        if j.sum()<2*xi*(I+mass.sum()):
                            continue
                        active+=1
                        on=r>=xi
                        hits+=on.sum()
                        assert on.sum()*f>=xi**2-1e-12 and w>=xi**2*(I+mass.sum())-1e-12
                        assert np.all(t[on]>=xi**2*f*I-1e-12) and np.all(mass[on]<=f*w/xi**2+1e-12)
                        keep+=j[on].sum()
                        G[p-2,l:a]+=f*r[on].sum()
                        for u,z in zip(c[on],r[on]):
                            G[p,u:u+m]+=z
                gap=min(gap,keep+2*xi*B-rows)
                assert gap>=-1e-10 and G.max()<=.5+1e-10 and B<=4+1e-12
                total+=keep
                A+=G
            err=abs(total-(A@pi).sum())
            assert err<1e-10 and hits>0
            yield [seed,q,xi,count,active,hits,total,err,gap,A.max()]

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
    for f in (shifted,senders,sampling,independent,grouping,budget,masses,minimum,balance,gridcore,cells,packing,allocation,persistence):
        store(f.__name__,f(),args.save)
