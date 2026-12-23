"""Direct finite checks of the signed receiver argument. No exponent fitting."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np, chain, dag, norm, mass, gibbs, projection, store, argparse
from itertools import product
from math import pi

def rule(n,L):
    x,w=np.polynomial.legendre.leggauss(n)
    return (x+1)*L/2,w*L/2

def Hdata(n,h,beta):
    ops,J,F=chain(n,2.5,h)
    H=sum(J.values())+sum(F)
    O=gibbs(H,beta)
    E,S=np.linalg.eigh(H)
    lam=E[:,None]-E[None,:]
    return H,O,ops,J,F,S,lam

def comm(a,b):
    return a@b-b@a

def spin():
    yield "n h probe double_error restore_z restore_x primitive first_time".split()
    for n,h in product(range(2,7),(.21,.68,1.3)):
        H,O,ops,J,F,S,lam=Hdata(n,h,.61)
        for i,(X,Y,Z) in enumerate(ops):
            dy=1j*comm(H,Y)
            dz=1j*comm(H,Z)
            parts=[comm(ops[k][1],comm(ops[k][1],dy)) for k in range(n) if k!=i]
            ref=[8*X@ops[k][2]/abs(i-k)**2.5 for k in range(n) if k!=i]
            z=-(dy-sum(parts)/4)/(2*h)
            x=comm(Y,z)/(2j)
            y=S@(np.exp(.46j*lam)*(dag(S)@Y@O@S))@dag(S)
            zt=S@(np.exp(.46j*lam)*(dag(S)@Z@O@S))@dag(S)
            res=[max(norm(a-b) for a,b in zip(parts,ref)),norm(z-Z),norm(x-X),norm(dz-2*h*Y),norm(1j*comm(H,zt)-2*h*y)]
            assert max(res)<1.e-10
            yield n,h,i,*res

def matrices(h,beta):
    H,O,ops,J,F,S,lam=Hdata(3,h,beta)
    m=len(H)
    U=np.kron(S,S.conj())
    P=[]
    for i in (1,2):
        Q,_,_,_=projection(3,J,F,range(i),beta,36)
        P.append(Q@dag(Q))
    A=2*np.eye(H.size)-sum(P)
    A=dag(U)@A@U
    x=(dag(S)@ops[0][1]@O@S).ravel()
    z=(dag(S)@ops[0][2]@O@S).ravel()
    e=lam.ravel()
    assert norm(x-1j*e*z/(2*h))<1.e-11
    return e,x,z,A

def osc(x,L):
    return L*np.exp(.5j*x*L)*np.sinc(x*L/(2*pi))

def window():
    yield "h beta T omega prefix_error primitive_error telescope_error displacement endpoint_error final_power".split()
    for h,beta in product((.31,1.19),(.19,.93)):
        e,x,z,A=matrices(h,beta)
        U=np.exp(1j*e)
        D=(U.conj()[:,None]*A)*U-A
        quad=lambda a,B: np.vdot(a,B@a).real
        for T,w in product((.4,1.7,4.8),(-2.2,-.4,0.,.71,2.7)):
            packet=lambda L:osc(e-w,L)*x
            p=packet(T)
            t,b=rule(48,T)
            direct=sum(g*np.exp(1j*(e-w)*s)*x for s,g in zip(t,b))
            err=norm(p-direct)
            prim=norm(2*h*p-(np.exp(1j*(e-w)*T)-1)*z-1j*w*osc(e-w,T)*z)
            disp=sum(g*quad(packet(s),D) for s,g in zip(t,b))
            anchor=packet(1)
            correction=sum(g*(quad(packet(s+1)-anchor,A)-quad(packet(s+1),A)) for s,g in zip(t,b))
            u,c=rule(32,1.)
            endpoints=sum(g*(quad(packet(T+s),A)-quad(packet(s),A)) for s,g in zip(u,c))
            tel=abs(disp-correction-endpoints)
            assert max(err,prim,tel)<2.e-9
            yield h,beta,T,w,err,prim,tel,disp/T**2,abs(disp-quad(p,A))/T**2,quad(p,A)/T**2

def wedge():
    yield "h beta T omega cutoff radius filtered_error displacement_shift support_pairs kept_pairs triangle_slack".split()
    for h,beta in product((.4,1.07),(.14,.86)):
        e,x,z,A=matrices(h,beta)
        diff=e[None,:]-e[:,None]
        D=(np.exp(1j*diff)-1)*A
        s,weights=rule(160,32.)
        t=np.r_[s,-s]
        u=np.r_[weights,weights]/np.sqrt(2*pi)
        for T,w,b,R in product((.8,2.1),(.7,-1.3,2.4),(1.3,2.1),(1.1,4.8)):
            y=osc(e-w,T)*x
            # A Gaussian symbol checks the Fourier scaling independently.
            # The compact plateau below is used for the support test.
            k=lambda r: np.exp(-.5*(b*r)**2)*b
            v=np.exp(1j*t[:,None]*e)*y
            forms=lambda G: np.einsum("ki,ij,kj->k",v.conj(),G,v).real
            y0=np.vdot(y,(D*np.exp(-.5*(diff/b)**2))@y).real
            y1=(u*k(t))@forms(D)
            y2=(u*(k(t-1)-k(t)))@forms(A)
            keep=(abs(e-w)<=R/T)
            # A C-infinity transition supported in [1,2].
            a=np.maximum(0.,abs(diff)/b-1.)
            g=lambda f: np.exp(-1/np.maximum(1.e-50,f))
            high=g(a)/(g(a)+g(1-a))
            m=keep[None,:]&keep[:,None]&(high>0)
            assert (abs(diff[m])>b-1.e-10).all()
            slack=2*R/T-np.max(abs(diff[m]),initial=0.)
            if abs(w)>R/T:
                assert (e[keep]*w>0).all()
            assert slack>=-1.e-11 and max(abs(y0-y1),abs(y1-y2))<2.e-8
            yield h,beta,T,w,b,R,abs(y0-y1),abs(y1-y2),int(keep.sum())**2,int(m.sum()),slack

def packets():
    yield "h beta steps lag prefix_parseval weight_error max_negative raw_distance positive_mass".split()
    for h,beta,n in product((.34,.87,1.65),(.1,.9),(12,29,56)):
        e,x,z,A=matrices(h,beta)
        U=np.exp(1j*e*.07)
        D=U.conj()[:,None]*A*U-A
        M=2*n+1
        V=np.exp(1j*.07*np.arange(n)[:,None]*e)*x
        total=np.zeros(M)
        for i in range(n):
            f=np.fft.fft(V[:i+1],n=M,axis=0)
            total+=np.einsum("ki,ij,kj->k",f.conj(),D,f).real/(M*n*n)
        pos=np.einsum("ki,ij,kj->k",f.conj(),A,f).real/(M*n*n)
        endpoint=np.vdot(V[-1]*U,A@(V[-1]*U)).real-np.vdot(x,A@x).real
        for lag in (0,1,2,n//3,n-1):
            k=np.arange(n-lag)
            # For each ordered pair the number of covering prefixes is n-lag-k.
            timed=np.sum((n-lag-k)*np.einsum("ki,ij,kj->k",V[:n-lag].conj(),D,V[lag:]).real)/(n*n)
            freq=total@np.cos(2*pi*lag*np.arange(M)/M)
            ref=np.einsum("ki,ij,kj->k",V[:n-lag].conj(),A,V[lag:]).real.sum()/(n*n)
            pw=pos@np.cos(2*pi*lag*np.arange(M)/M)
            assert abs(timed-freq)<1.e-10 and abs(ref-pw)<1.e-10 and pos.min()>=-1.e-12
            assert abs(np.einsum("ki,ij,kj->k",V.conj(),D,V).real.sum()-endpoint)<1.e-10
            yield h,beta,n,lag,abs(timed-freq),abs(ref-pw),max(-total.min(),0),np.sum(abs(total-pos)),pos.sum()
def physical():
    """One genuine receiver. Work with implicit range maps instead of a 65536-square matrix."""
    yield "length field beta offset integrated absolute matched floor_error primitive_error projection_residual mass".split()
    n=8
    h,beta=.82,.12
    H,O,ops,J,F,S,lam=Hdata(n,h,beta)
    worst=[]
    def make_cut(i):
        G,root,err=projection(n,J,F,range(i),beta,steps=10,factors=True)
        a=2**i
        b=len(root)
        def lift(v):
            return G@np.kron(v,root)@dag(G)
        def restrict(v):
            z=(dag(G)@v@G).reshape(a,b,a,b)
            return np.einsum("iajb,ab->ij",z,root.conj())
        def P(v):
            # Conjugate gradients for the normal equations of one range map.
            t=restrict(v)
            sol=np.zeros_like(t)
            r=t.copy()
            p=r.copy()
            for _ in range(22):
                if norm(r)<1.e-11:
                    break
                u=restrict(lift(p))
                step=mass(r)/np.vdot(p,u).real
                sol+=step*p
                new=r-step*u
                p=new+mass(new)/mass(r)*p
                r=new
            ans=lift(sol)
            residue=norm(restrict(v-ans))
            worst.append(residue)
            assert residue<1.e-9
            return ans
        assert norm(P(O)-O)<1.e-9
        return P
    P3,P6,P7=[make_cut(i) for i in (3,6,7)]
    # The three cuts are 6,7,8, with the formal left label z=5.
    # q=0, d=1, p=2, physical y=8. Only the g=1 receiver term remains.
    # The far part of the column keeps site 1. The g>=2 prefix is outside.
    sign=ops[0][2].diagonal().real
    y=ops[-1][2].diagonal().real
    def leaf(v):
        return P6(P7(v))
    def channels(v):
        a=leaf(v)
        q=v-P6(v)
        left=leaf(P3(y[:,None]*q))
        right=leaf(P3(q*y))
        b=4*(sign[:,None]*left-right*sign)/7**2.5
        return np.stack([a.ravel(),b.ravel()])
    def evolve(v,t):
        return S@(np.exp(1j*lam*t)*(dag(S)@v@S))@dag(S)
    def current(l,r):
        return (1j*l[1].conj()*r[0]).real
    V=ops[0][1]@O
    Z=ops[0][2]@O
    start=.55
    T=.68
    nodes,w=rule(11,T)
    X=np.stack([channels(evolve(V,start+t)) for t in nodes])
    integral=np.tensordot(w,X,axes=(0,0))
    boundary=channels((evolve(Z,start+T)-evolve(Z,start))/(2*h))
    err=norm(integral-boundary)
    whole=current(boundary,boundary)
    assert err<2.e-8 and norm(whole)>1.e-13
    for delta in (.05,.11,.16,.23,.34,.45):
        near,far=np.zeros_like(whole),np.zeros_like(whole)
        for i,u in enumerate(nodes):
            for j,v in enumerate(nodes):
                x=w[i]*w[j]*.5*(current(X[i],X[j])+current(X[j],X[i]))
                if abs(u-v)<=delta:
                    near+=x
                else:
                    far+=x
        pair=np.minimum(np.maximum(near,0),np.maximum(-far,0))
        delta_err=abs(whole-near-far).sum()
        assert delta_err<2.e-9
        assert np.all(pair+abs(near+far)>=near-1.e-14)
        yield T,h,beta,delta,near.sum(),abs(near).sum(),pair.sum(),delta_err,err,max(worst),mass(integral)

def matching():
    yield "seed widths delta short long shared lost matched_defect charge_defect block_norm".split()
    # Finite real and imaginary channels with a common bounded primitive.
    # This table is purely algebraic and does not model a fast chain.
    for seed,count in product(range(9),(2,4,7)):
        rng=np.random.default_rng(8071+seed)
        row=rng.standard_normal((12,8))+1j*rng.standard_normal((12,8))
        recv=rng.standard_normal((count,3,12,8))+1j*rng.standard_normal((count,3,12,8))
        freq=np.linspace(.38,2.3,8)
        recv+=1j*row[None,None,:,:]*(.6 if seed%2==0 else -.6)
        T=14.
        s,w=rule(48,T)
        phases=np.exp(1j*s[:,None]*freq)
        a=np.einsum("ak,tk->at",row,phases)
        b=np.einsum("dyak,tk->dyat",recv,phases)
        def prim(x):
            return np.einsum("...k,k->...",x,osc(freq,T))
        full=(1j*prim(recv).conj()*prim(row)).real
        for r in (.5,1.,2.,4.):
            kernel=w[:,None]*w[None,:]
            near=abs(s[:,None]-s[None,:])<=r
            cross=lambda g:(1j*np.einsum("dyat,at->dya",b.conj(),a@g.T)).real
            P=cross(kernel*near)
            D=cross(kernel*~near)
            individual=np.minimum(P.clip(min=0),(-D).clip(min=0))
            total=np.minimum(np.minimum(P.sum(1).clip(min=0),(-D.sum(1)).clip(min=0)),individual.sum(1))
            slack=total-P.sum(1)+abs(P+D).sum(1)
            assert slack.min()>-1.e-8 and abs(full-P-D).max()<1.e-8
            M=np.sum(abs(a)**2*w,axis=-1)
            B=np.sum(abs(b)**2*w,axis=(1,3))
            number=(individual>0).sum(1)
            # Exact operator norm of the finite short-lag averaging matrix.
            op=norm(np.sqrt(kernel)*near,2)
            assert (total**2<=number*M*B*op**2+1.e-8).all()
            threshold=number*M*.35
            lost=total*(total>threshold)
            assert (lost<=B*op**2/.35+1.e-9).all()
            yield seed,count,r,P.sum(),D.sum(),total.sum(),lost.sum(),abs(P+D-full).max(),max(0.,-slack.min()),op


def twins():
    yield "h beta T S eps pairing_error overlap_error scale_error gaussian_error weighted_signal".split()
    # Integrate in the carrier and compare with a direct autocorrelation.
    for h,beta in product((.45,1.1),(.13,.75)):
        e,x,z,A=matrices(h,beta)
        keep=(np.abs(x)>1.e-10)&(abs(e)>.12)&(abs(e)<9.)
        e,x,A=e[keep],x[keep],A[keep][:,keep]
        delta=e[None,:]-e[:,None]
        D=A*(np.exp(1j*delta)-1)
        for eps in (.07,.12):
            def bump(u):
                return np.exp(-1/np.maximum(1.e-50,1-(u/eps)**2))
            a,b=rule(120,2*eps)
            a-=eps
            vol=b@bump(a)
            g=lambda u:bump(u)/vol
            def corr(y):
                y=np.asarray(y)
                flat=(y-1).ravel()
                slope=np.maximum(0.,1-abs(flat)/(2*eps))
                point=slope[:,None]*a[None,:]-flat[:,None]/2
                return (slope*((g(point)*g(point+flat[:,None]))@b)).reshape(y.shape)
            u,q=rule(220,4*eps)
            u+=1-2*eps
            q*=corr(u)
            assert abs(q.sum()-1)<1.e-9,q.sum()
            for S in (.54,1.63,3.17):
                knots=np.unique(np.concatenate([S*e+i*eps-j for i,j in product((-1,1),(0,1))]))
                t,k=rule(80,1.)
                width=np.diff(knots)[:,None]
                w=(knots[:-1,None]+t*width).ravel()
                wt=(k*width).ravel()
                dif=S*e[None,:]-w[:,None]
                P,R=g(dif)*x,g(dif-1)*x
                actual=-2*wt@np.einsum("ki,ki->k",P.conj(),R@D.T).imag
                overlap=np.max(np.abs(np.einsum("ki,ki->k",P.conj(),R)))
                expected=-2*np.vdot(x,(D*corr(S*delta))@x).imag
                err=abs(actual-expected)
                assert overlap<1.e-12 and err<3.e-8,(overlap,err)
                for T in (.23,.85,1.34):
                    # Direct integration over S for each positive gap, rescaled
                    # to the compact support of w. Compare to a Gaussian average
                    # in real time, independently integrating the unit step.
                    d=delta.ravel()
                    pos=d>0
                    filt=np.zeros_like(d)
                    filt[pos]=(-np.expm1(-.5*(T*d[pos,None]/u)**2)@q)/d[pos]
                    lhs=-2*np.vdot(x,(D*filt.reshape(A.shape))@x).imag
                    steps,ds=rule(34,1.)
                    step=sum(m*np.exp(1j*r*delta) for r,m in zip(steps,ds))
                    acoef=A*step
                    freq=np.exp(-.5*(T*d[:,None]/u)**2)@q
                    rhs=np.vdot(x,(acoef*(freq.reshape(A.shape)-1))@x).real
                    tau,dt=rule(192,20.)
                    tau-=10.
                    dt*=np.exp(-tau**2/2)/np.sqrt(2*pi)
                    # Evaluate only distinct frequencies at Gauss nodes.
                    freq0=np.unique(d)
                    raw=0.
                    for r,m in zip(u[::4],q[::4]):
                        raw+=m*(np.cos((T/r)*freq0[:,None]*tau[None,:])@dt)
                    # This independent check uses a subset of u nodes on both sides.
                    exact=np.exp(-.5*(T*freq0[:,None]/u[None,::4])**2)@q[::4]
                    ge=np.max(abs(raw-exact))
                    assert abs(lhs-rhs)<1.e-9 and ge<1.e-9,(lhs,rhs,ge)
                    yield h,beta,T,S,eps,err,overlap,abs(lhs-rhs),ge,lhs
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--tables",nargs="+")
    args=parser.parse_args()
    for source in (spin,window,wedge,packets,physical,matching,twins):
        if not args.tables or source.__name__ in args.tables:
            store(source.__name__,source(),args.save)
