"""Numerical diagnostics for note 58. All use finite systems."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import *

def labels(ms):
    n=sum(ms)+len(ms)+1
    a=np.arange(2**n)
    z=(a[:,None]>>np.arange(n-1,-1,-1))%2
    flips=a[:,None]^(1<<np.arange(n-1,-1,-1))
    live=np.ones(len(a),bool)
    f=1.-2*z[:,-1]
    length=np.zeros(len(a))
    w=np.zeros(len(a))
    pos=0
    for j,m in enumerate(ms):
        err=(z[:,pos:pos+m]!=(j%2)).sum(1)
        hit=live&(err==0)
        w+=live*(err==1)/m
        f[hit]=1.-2*z[hit,pos+m]
        length[hit]=m
        live[hit]=False
        pos+=m+1
    g=f/np.maximum(length,1)*(~live)
    d=abs(g[:,None]-g[flips]).sum(1)
    assert (d<=4*(~live)+2*w+1e-12).all()
    return 1-2*z,flips,f,g,d,~live,w

def repairs():
    yield ["spins","blocks","minimum","bias","q","EW","EW2","D2","moment_slack"]
    for ms in ([1],[1,2],[2,2],[1,2,3],[1,1,2,2],[3,4,4],[2,2,2,2],[1,1,1,1,2]):
        z,a,f,g,d,hit,w=labels(ms)
        for b in [-.14,0.,.31]:
            pi=np.exp(b*((z[:,1:]*z[:,:-1]).sum(1)+.27*z.sum(1)))
            pi/=pi.sum()
            C=(pi[a]/pi[:,None]).max()
            q=pi@hit
            assert pi@w<=C*q+1e-12
            slack=pi@w/ms[0]+2*C*C*q-pi@(w*w)
            assert slack>=-1e-12
            yield [z.shape[1],len(ms),ms[0],b,q,pi@w,pi@(w*w),pi@(d*d),slack]

def work():
    yield ["n","beta","h","q","work","work_error","flip_floor","variation_ratio","min_distance","dual_lower","conservation_error"]
    for ms in ([1],[2],[1,1],[1,2],[2,2]):
        z,a,f,g,d,hit,w=labels(ms)
        n=z.shape[1]
        for beta,h in [(.23,.43),(.91,.76),(1.42,.33),(.17,16.)]:
            ops,J,fields=chain(n,2.5,-h)
            H=sum(J.values())+sum(fields)
            O=gibbs(H,beta)
            rho=(O@O).real
            pi=np.diag(rho)
            idx=np.arange(len(pi))
            C=np.exp(2*beta*max(sum(abs(M[0,0]) for ij,M in J.items() if i in ij) for i in range(n)))
            assert (pi[a]/pi[:,None]).max()<=C+1e-9
            off=rho[a,idx[:,None]]
            low=(off/pi[:,None]).min()
            assert low+1e-10>=np.tanh(beta*h)/C
            L=lambda A:H@A-A@H
            A=f[:,None]*O
            G=g[:,None]*O
            score=np.vdot(L(G),A).real
            alt=h*(g[:,None]*(f[:,None]-f[a])*off).sum()
            assert abs(score-alt)<2e-10 and score>0
            ratio=norm(L(G))/(h*np.sqrt(C*(pi@(d*d))))
            assert ratio<=1+1e-9
            B=ops[0][2]@O
            K=norm(L(B))
            lower=(score-K*norm(G))/norm(L(G))
            dist,err=[],[]
            for t in [-1.2,0.,.5,2.4]:
                U=unitary(H,t)
                V=U@B@dag(U)
                dist.append(norm(V-A))
                err.append(abs(norm(L(V))-K))
            assert min(dist)>=lower-1e-9 and max(err)<1e-9
            yield [n,beta,h,pi@hit,score,abs(score-alt),low,ratio,min(dist),lower,max(err)]

def tracial():
    yield ["m","q","distance_to_fallback","upper","sqrt_q","p_second_hit"]
    for m in (1,2,4,8,16,32,48,60,100,200,400,800):
        p=2.**(-m)
        log_none=np.log1p(-p)/p
        q=-np.expm1(log_none)
        two=q-np.exp(log_none)/(1-p)
        assert q>=.63 and two>0
        yield [m,q,np.sqrt(2*q),2*np.sqrt(q),np.sqrt(q),two]
def radius():
    # Conservative bounds for contiguous blocks, no large matrix construction.
    yield ["J0","beta","h","log2_m","uniform_q_floor","field_cost","radius"]
    for J,beta,h in ((.01,1.,1.),(.1,.5,1.),(.35,.42,.6),(1.,1.,1.)):
        star=10*J/3
        C=np.exp(2*beta*star)
        q=-np.expm1(-np.exp(-12*beta*J))
        rate=2*h*np.tanh(beta*h)/C/(C+1)
        for logm in [6,12,24,36,48]:
            M=2.**logm
            radius=(rate*np.sqrt(q)-2*(h+star)/M)/(h*np.sqrt(C*(32+8*(C/M+2*C*C))))
            if logm==48:
                assert radius>0
            yield [J,beta,h,logm,q,rate,max(radius,0.)]

def echo():
    yield ["m","n","angle","field_exact","field_formula","full","comm_norm","error","duhamel_bound"]
    for m,N in ((1,2),(2,2),(3,1)):
        z,fl,f,g,d,hit,w=labels([m]*N)
        n=z.shape[1]
        h=.71
        ops,J,fields=chain(n,2.5,h)
        Hx=sum(fields)
        H=Hx+sum(J.values())
        star=max(sum(abs(M[0,0]) for ij,M in J.items() if i in ij) for i in range(n))
        F=np.diag(f)
        for a in (.03,.12,.22,.45):
            t=a/h
            U=unitary(H,t)
            V=unitary(Hx,t)
            full=U@F@dag(U)
            ref=V@F@dag(V)
            p=np.sin(a)**2
            Q=2.**(-m)
            same=Q*(1-p)**m
            neither=1-2*Q+same
            both=neither**N
            match=same*sum(neither**i for i in range(N))
            ans=(1-2*p)*(both+match)
            exact=np.trace(F@ref).real/len(f)
            assert abs(exact-ans)<1e-10
            err=norm(ref-full)/np.sqrt(len(f))
            bound=star*np.sqrt(1+2*m)*(2*h*t*t+8*h*h*t**3/3)
            assert err<=bound+1e-10
            yield [m,n,a,exact,ans,np.trace(F@full).real/len(f),
                   norm(H@F-F@H)/np.sqrt(len(f)),err,bound]

def asymptotic():
    yield ["m","w","survival","shared_fallback","same_finite","field_corr","residual","contraction","unitary"]
    for m in [2,4,8,16,32,64,128,256,512,768,1000]:
        Q=2.**(-m)
        b=np.exp(np.log1p(-Q)/Q)
        for w in (.25,.5,1.):
            p=np.sin(w/m**(1/3))**2
            surv=np.exp(m*np.log1p(-p))
            both=np.exp(np.log1p(-Q*(2-surv))/Q)
            same=surv*(1-both)/(2-surv)
            corr=(1-2*p)*(both+same)
            assert same<=surv and both>=0
            yield [m,w,surv,both,same,corr,corr-b*b*(1-2*p),np.sqrt(1-b*b),np.sqrt(2-2*b)]

def thermal():
    yield ["n","beta","h","a","b","q","D2","right2","kms2","slice_error","distance_error","low_weight"]
    for ms in ([1,1],[1,2],[2,2],[4]):
        z,fl,f,g,d,hit,w=labels(ms)
        n=z.shape[1]
        for beta,h in [(.21,.73),(.61,1.3),(1.1,.59)]:
            ops,J,fields=chain(n,2.5,-h)
            H=sum(fields)+sum(J.values())
            O=gibbs(H,beta)
            pi=np.diag(O@O).real
            a=pi@(f*hit)
            b=pi@(~hit)
            D=a+b*z[:,-1]
            assert abs(a)+b<=1+1e-10
            assert abs(pi@(D**2)-a*a-b*b)<1e-10
            G=f-D
            G0=G[:,None]*O
            path=np.abs(O)**2
            assert abs(path.sum()-1)<1e-10 and path.min()>=0
            val=G@path@G
            E,U=np.linalg.eigh(H)
            pair=dag(U)@G0@U
            delta=E[:,None]-E[None,:]
            kms=norm(pair*np.exp(-beta*delta/4))**2
            assert abs(val-kms)<1e-9
            low=norm(pair*(abs(delta)<=1))
            assert low<=np.exp(beta/4)*np.sqrt(kms)+1e-9
            err=norm(G0)**2-1+a*a+b*b
            assert abs(err+2*np.vdot(G0,D[:,None]*O).real)<1e-9
            yield [n,beta,h,a,b,1-b,a*a+b*b,norm(G0)**2,kms,abs(val-kms),err,low]

def contour():
    yield ["n","beta","w","lambda","adjoint","response","shift_error","adjoint_error"]
    n=4
    ops,J,fields=chain(n,2.5,.8)
    H=sum(fields)+sum(J.values())
    E,U=np.linalg.eigh(H)
    basis=np.kron(U,U.conj())
    y=(E[:,None]-E[None,:]).ravel()
    diff=y[None,:]-y[:,None]
    for beta in (.27,.84):
        pr=[]
        for i in range(1,4):
            B=projection(n,J,fields,range(i),beta)[0]
            pr.append(dag(basis)@B@dag(B)@basis)
        step=np.exp(1j*y)
        A=(pr[2]-pr[1])@(step[:,None]*pr[0])
        B=(pr[2]-pr[1])@(step.conj()[:,None]*pr[0])
        R=step.conj()[:,None]*A-B*step[None,:]
        x=dag(basis)@(ops[0][2]@gibbs(H,beta)).ravel()
        for adj,T in enumerate((R,dag(R))):
            for w in (1.,2.5,5.):
                lam=beta/6
                damp=np.exp(-.5*w*w*diff**2)
                moved=np.exp(.5*(lam/w)**2-.5*(w*diff+lam/w)**2)
                true=np.exp(lam*y)*((T*damp)@x)
                shifted=(T*moved)@(np.exp(lam*y)*x)
                err=norm(true-shifted)
                adjerr=norm(dag(T*damp)-dag(T)*damp)
                assert max(err,adjerr)<1e-10
                yield [n,beta,w,lam,adj,norm(true),err,adjerr]

def exchange():
    yield ["n","cut","beta","joint","independent","empty_weight","swap_error","relative_error"]
    for n in (4,5,6):
        ops,J,fields=chain(n,2.5,-.63)
        H=sum(fields)+sum(J.values())
        for cut in (1,n//2):
            cross=[A for (i,j),A in J.items() if i<cut<=j]
            K=sum(cross)
            cost=sum(abs(A[0,0]) for A in cross)
            # Integration with all crossing edges closed reduces to split chains.
            for beta in (.31,.94):
                def events(A):
                    e,u=np.linalg.eigh(A)
                    O=(u*np.exp(-beta*e/2))@dag(u)
                    paths=abs(O)**2
                    z=np.arange(2**n)
                    left=((z>>(n-1))==0)[:,None]&((z>>(n-1))==1)[None,:]
                    right=((z%2)==0)[:,None]&((z%2)==0)[None,:]
                    return [paths[mask].sum() for mask in [left&right,left,right,np.ones_like(left)]]
                a,b,c,d=events(H)
                A,B,C,D=events(H-K)
                common=np.exp(-2*beta*cost)/d**2
                p=common*A*D
                r=common*B*C
                orig=a/d
                prod=b*c/d**2
                assert abs(p-r)<1e-10
                assert p<=min(orig,prod)+1e-10
                assert p>=np.exp(-4*beta*cost)*max(orig,prod)-1e-10
                yield [n,cut,beta,orig,prod,p,abs(p-r),abs(orig/prod-1)]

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

def folded():
    yield ["n","beta","shift","transport","order_error","root_rejection","leakage"]
    n=5
    _,J,fields=chain(n,2.5,.37)
    H=sum(J.values())+sum(fields)
    for beta in (.25,.51):
        # Inner hole at site 2, enlarged hole at 1,2,3.
        A,e=projection(n,J,fields,[0,4],beta)
        B,f=projection(n,J,fields,[0,4,1,3],beta)
        C,g=projection(n,J,fields,[0,1,3,4],beta)
        gap=norm(C-B@(dag(B)@C))
        root=gibbs(H,beta).ravel()
        err=norm(root-B@(dag(B)@root))
        assert max(gap,err)<1e-7
        for s in (0.,.1,.4,1.,2.1):
            U=unitary(H,s)
            W=np.kron(U,U.conj())@A
            leak=norm(W-B@(dag(B)@W),2)
            assert leak<=1+1e-9
            yield [n,beta,s,max(e,f,g),gap,err,leak]

def signed():
    yield ["n","beta","parity","t","signed","unsigned","odd_error","kernel_error","early"]
    n=5
    ops,J,fields=chain(n,2.5,.61)
    H=sum(J.values())+sum(fields)
    def U(t,v):
        a=unitary(H,t)
        return (a@v.reshape(a.shape)@dag(a)).ravel()
    for beta in (.22,.49):
        Ps=[None]+[projection(n,J,fields,range(i),beta)[0] for i in range(1,n)]
        P=lambda i,v: Ps[i]@(dag(Ps[i])@v) if i else np.zeros_like(v)
        D=lambda i,v:P(i+1,v)-P(i,v)
        def jump(s,v):
            return sum(c*D(k+m,U(s,D(k,v))) for m,c in [(2,2),(3,1)] for k in range(n-1-m))
        R=lambda v:U(-1,jump(1,v))-jump(-1,U(1,v))
        for j,parity in ((2,1),(1,-1)):
            x=(ops[0][j]@gibbs(H,beta)).ravel()
            E=lambda t:U(-t,R(U(t,x)))
            for t in (-.5,0.,.2,1.1,2.4,4.):
                odd=norm(E(-1-t)+parity*E(t).conj())
                s,r=-.82,.19
                inner=np.vdot(E(t+s),E(t+r))
                check=np.vdot(R(U(t+s,x)),U(s-r,R(U(t+r,x))))
                assert max(odd,abs(check-inner))<1e-8
                yield [n,beta,parity,t,np.vdot(x,E(t)).real,norm(E(t)),odd,abs(check-inner),norm(E(0.))]

def selection():
    yield ["width","count","power","minimum_gap","uniform_power","symmetry_error"]
    for k in range(1,15):
        d=2**k
        sh=np.linspace(-d**.68,d**.68,9)
        # A finite orbit with two real frequencies and their two quadratures.
        t=np.arange(13.)[:,None]+sh[None,:]
        X=np.stack([np.cos(t/d**.75),np.sin(t/d**.75),np.cos(.57*t),np.sin(.57*t)],axis=0).reshape(-1,len(sh))/np.sqrt(26)
        A=X.T@X
        # Enumerate the supports of all faces to find a minimizing mixture.
        low=2.
        for mask in range(1,2**len(sh)):
            ii=np.flatnonzero((mask>>np.arange(len(sh)))%2)
            B=A[np.ix_(ii,ii)]
            a=np.ones((len(ii),1))
            z=np.block([[B,a],[a.T,np.zeros((1,1))]])
            w=np.linalg.lstsq(z,np.eye(len(ii)+1)[-1],rcond=1e-12)[0][:-1]
            if min(w)>=-1e-10 and abs(w.sum()-1)<1e-8 and w@B@w<low:
                low=w@B@w
                opt=X[:,ii]@w
        gap=(X.T@opt-low).min()
        assert gap>=-1e-8 and low<=A.mean()+1e-8
        yield [d,len(sh),low,gap,A.mean(),norm(A-A[::-1,::-1])]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    for f in (work,repairs,tracial,folded,signed,selection,radius,echo,asymptotic,thermal,contour,exchange):
        store(f.__name__,f(),args.save)
