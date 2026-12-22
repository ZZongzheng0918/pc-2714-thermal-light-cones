"""Exact decompositions and numerical controls used in the paper."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse
from orbit import real_case,opsum
from functools import lru_cache
power=np.linalg.matrix_power
def polar(A):
    return (A+dag(A))/2

def chi(x):
    u=abs(x)-1.
    a=np.exp(-1./np.maximum(1.-u,1.e-8))
    b=np.exp(-1./np.maximum(u,1.e-8))
    return a/(a+b)

def lin(V,H,T):
    return sum(power(V,T-1-j)@H@power(V,j) for j in range(T))

def filt(U,D,f):
    return sum((f[j,i]*D[j]@U@D[i] for j,i in zip(*np.nonzero(f))),np.zeros_like(U))

def onecase(n):
    return real_case(n,.64,.73)

cases=lru_cache(None)(onecase)
def spin():
    yield "sites sign steps g velocity signed_split d_split spectral_split linear_telescope high_remainder gram_identity hermitian_tangent".split()
    for n in (3,4):
        W,x,D,A,sets=cases(n)
        a,Q=np.linalg.eigh(A)
        m=a[:,None]-a
        idx=np.arange(n)
        d=idx[:,None]-idx
        for sign in (-1,1):
            V=dag(Q)@W(sign)@Q
            for T in (1,2,4):
                U=power(V,T)
                y=dag(Q)@x
                R=W(sign*T)
                v=np.vdot(R@x,A@R@x)-np.vdot(x,A@x)
                vd=np.vdot(U@y,(m*U)@y)
                assert abs(v-vd)<3e-10
                up=filt(R,D,np.maximum(d,0))
                dn=filt(R,D,np.maximum(-d,0))
                eps=norm(A@R-R@A-up+dn)
                for g in (.42,.7,1.15,2.1):
                    w=m*chi(m/g)
                    lo=w*U
                    h1=np.maximum(m,0)*(1-chi(m/g))
                    h2=np.maximum(-m,0)*(1-chi(m/g))
                    H=(h1-h2)*U
                    ds=d*chi(d/g)
                    dL=filt(R,D,ds)
                    dH=filt(R,D,d-ds)
                    e1=norm(A@R-R@A-dL-dH)
                    e2=norm(lo+H-m*U)
                    v0=lin(V,w*V,T)
                    v1=lin(V,h1*V,T)
                    v2=lin(V,h2*V,T)
                    e3=norm(lo-v0+(h1*U-v1)-(h2*U-v2))
                    G=w*V
                    J=polar(G@dag(V))
                    phase=np.exp(1j*a/g)
                    C0=dag(Q)@sets[0]@Q
                    C1=dag(Q)@sets[1]@Q
                    Y=np.r_[y,U@y]
                    F=np.column_stack((U@C0,-C1))
                    p=np.tile(phase,2)
                    lhs=(norm(F@(p*Y))**2+norm(F@(p.conj()*Y))**2)/2
                    rhs=norm(F@Y)**2+np.vdot(Y,((dag(F)@F)*((p[:,None]*p.conj()).real-1))@Y)
                    e4=abs(lhs-rhs)
                    e5=norm(J@V-.5*(G+V@dag(G)@V))
                    assert max(eps,e1,e2,e3,e4,e5)<5.e-10
                    yield n,sign,T,g,v.real/T,eps,e1,e2,e3,norm(H-v1+v2)/T,e4,e5

def phase():
    yield "sites theta phase_error scaled_error linear_moment zero_sum abel".split()
    for n in (3,4):
        W,x,D,A,S=cases(n)
        a,Q=np.linalg.eigh(A)
        tilde=[(Q*np.maximum(0.,1-abs(a-i)))@dag(Q) for i in range(n)]
        H=[sum(D[:k])-sum(tilde[:k]) for k in range(1,n)]
        m=norm(A-opsum(tilde,range(n)))
        z=norm(sum(H))
        for th in (2.**np.arange(-15.,4.)):
            t=np.exp(1j*th*np.arange(n))
            E=(Q*np.exp(1j*th*a))@dag(Q)
            D0=opsum(D,t)
            err=norm(D0-E,2)
            ab=norm(D0-opsum(tilde,t)-(np.exp(-1j*th)-1)*sum((t[i+1]*np.eye(len(a))-E)@h for i,h in enumerate(H)))
            assert max(ab,z,m)<2.e-10
            assert err/min(1.,th**(4/3))<4
            yield n,th,err,err/min(1.,th**(4/3)),m,z,ab

def dual():
    yield "sites sign steps edges epsilon norm_reconstruction energy_gap penalty_excess oriented_error".split()
    for n in (3,4):
        W,x,D,A,S=cases(n)
        I=np.eye(len(x))
        d=np.arange(n)[:,None]-np.arange(n)
        for sg in (-1,1):
            for T in (1,2):
                U=W(sg*T)
                def oriented(X):
                    return filt(X,D,np.maximum(d/T,0)-np.maximum(0,1-abs(d/T-1)))
                E=oriented(U)-dag(oriented(dag(U)))+filt(U,D,np.maximum(0,1-abs(d/T-1))-np.maximum(0,1-abs(d/T+1)))
                o=norm((A@U-U@A)/T-E)
                for L in (1,3,7):
                    for eps in (.09,.2,.47):
                        invs=[np.linalg.inv(polar(K)+eps**2*I) for K in S]
                        rows=[(W(sg*T*(i+j)),(i+2*j)%3) for i in range(L) for j in (0,1)]
                        B=sum(dag(V)@invs[k]@V for V,k in rows)/L
                        z=np.linalg.solve(B,x)
                        ys=[invs[k]@V@z for V,k in rows]
                        rec=norm(sum(dag(V)@y for (V,k),y in zip(rows,ys))/L-x)
                        en=sum(np.vdot(y,S[k]@y).real for (V,k),y in zip(rows,ys))/L
                        pen=eps**2*sum(norm(y)**2 for y in ys)/L
                        gap=abs(en+pen-np.vdot(x,z))
                        viol=max(0.,pen-np.vdot(x,z).real)
                        assert max(rec,gap,viol,o)<5.e-10
                        yield n,sg,T,L,eps,rec,gap,viol,o

def freq():
    yield "size steps seed power_cancel first_order_cancel linear_error power_error filter_error".split()
    grid=128
    theta=2*np.pi*np.arange(grid)/grid
    for N in (3,6,9):
        for T in (1,2,4,6):
            r=2*T+1
            for seed in range(7):
                rng=np.random.default_rng(seed+N*1000+T*100)
                def unitary():
                    return np.linalg.qr(rng.normal(size=(N,N))+1j*rng.normal(size=(N,N)))[0]
                V=unitary()
                Q=unitary()
                b=rng.integers(-2,3,N)
                A=rng.integers(0,28,N)
                A[0]=0
                A[-1]=27
                d=A[:,None]-A
                def band(m): return np.maximum(m/r,0)*(chi(m/(2*r))-chi(m/r))
                wave=band(np.fft.fftfreq(grid)*grid)
                kernel=np.fft.fft(wave)/grid
                p=l=fil=0.
                mx=0.
                for th,k in zip(theta,kernel):
                    W=((Q*np.exp(1j*b*th))@dag(Q))@V
                    F=V*np.exp(1j*d*th)
                    a=power(F,T)
                    c=power(W,T)
                    diff=a-c-lin(V,F-W,T)
                    op=lambda X:norm(X,2)
                    bound=T*(T-1)/2*op(F-W)*(op(F-V)+op(W-V))
                    mx=max(mx,op(diff)-bound)
                    p+=k*c
                    l+=k*lin(V,W,T)
                    fil+=k*diff
                ref=band(d)*power(V,T)-lin(V,band(d)*V,T)
                e=norm(fil-ref)
                assert max(mx,norm(p),norm(l),e)<4e-10
                yield N,T,seed,norm(p),norm(l),mx,norm(ref),e

def star():
    yield "m a arms edges relaxed_cost min_mixed mean_scalar one_step_gap shifted_observation ratio".split()
    for j in range(6,29,2):
        m=float(2**j)
        for h in (0.5,.75,1.):
            a=m**h
            # Lengths are in units of T. Rotation angles use s/T.
            k=1+int(np.floor(.5*np.log2(a)))
            pos=np.r_[0.,(m/np.sqrt(a))*2.**np.arange(k)]
            e=np.eye(k+1)[0]
            u=np.r_[0.,1/pos[1:]]
            w=norm(u)
            u/=w
            y=np.r_[0.,np.ones(k)/np.sqrt(k)]
            x=(e+y)/np.sqrt(2)
            def R(t):
                s=np.sin(t*w)
                c=-2*np.sin(.5*t*w)**2
                return np.eye(k+1)+s*(np.outer(u,e)-np.outer(e,u))+c*(np.outer(e,e)+np.outer(u,u))
            d=pos[:,None]-pos
            U=R(1.)
            L=d*U
            out=U*(np.maximum(d,0)-np.maximum(0.,1.-abs(d-1.)))
            assert norm(e@out)==0.
            shifted=norm(e@U@out)
            gap=max((pos[b]-pos[c])*norm(U[b:,:c+1],2) for b in range(1,k+1) for c in range(b))
            eps=a/m
            st=int(a**.25)
            def cost(t):
                z=R(t)@e
                return z[0]**2/(1+eps**2)+norm(z[1:])**2/eps**2
            cs=max(cost(t)+cost(t+1) for t in range(st))
            val=min((R(t+1)@y)@L@(R(t)@e) for t in range(st))
            avg=((R(st)@x)@(pos*(R(st)@x))-x@(pos*x))/st
            assert cs<7 and gap<2 and val>0 and avg>0
            yield m,a,k,st,cs,val,avg,gap,shifted,val/np.sqrt(k)

def product():
    yield "size steps split r low_forbidden leibniz cancellation balanced_remainder leftover".split()
    rng=np.random.default_rng(4747)
    for n in (6,12,19):
        A=rng.integers(0,101,n)
        A[:4]=[0,3,40,86]
        d=A[:,None]-A
        V=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
        for T in (2,3,4,7,11,16):
            for r in (4,8,13,21,33):
                band=np.maximum(d/r,0)*(chi(d/(2*r))-chi(d/r))
                phi=lambda X:X*band
                lo=lambda X:X*chi(16*d/r)
                def rem(X,Y):
                    return phi(X@Y)-phi(X)@Y-X@phi(Y)
                k=T//2
                X=power(V,k)
                Y=power(V,T-k)
                block=rem(X,Y)
                drop=norm(rem(lo(X),lo(Y)))
                mixed=norm(block-rem(X-lo(X),Y)-rem(lo(X),Y-lo(Y)))
                # Direct sum over the intermediate spectral index, without a filter oracle.
                explicit=sum(X[:,j,None]*Y[j,None,:]*(band-band[:,j,None]-band[j,None,:]) for j in range(n))
                err=norm(explicit-block)
                def split(t):
                    if t==1:
                        return np.zeros_like(V)
                    a=t//2
                    x,y=power(V,a),power(V,t-a)
                    return rem(x,y)+split(a)@y+x@split(t-a)
                total=phi(power(V,T))-lin(V,phi(V),T)
                linear=norm(split(T)-total)
                assert max(drop,mixed,err,linear)<2e-10
                yield n,T,k,r,drop,err,mixed,linear,norm(total)

def prefix():
    yield "D group gap remaining admissible first_ratio ordinary_root tree_ratio".split()
    for D in (9,16,33,127,513,2048,8193,123457):
        for group in (0,D//4,D//2,3*D//4):
            for gap in sorted(set([1,2,max(1,(D-group)//4),D-group])):
                # first group ends at position zero, current cut at group
                remaining=D-group-gap
                h=1+group+gap
                assert remaining>=0
                # Square of the actual infinite-tail upper estimate divided by budget.
                ratio=h/(1.+D)
                assert ratio<=1.
                for T in (1,max(2,D//7),D):
                    radius=(T/(D**1.5))*np.sqrt(D+1)
                    # Numerical scalar check of the dyadic node summation including ceilings.
                    ell=lambda x: (1+np.log(2.+x))**.19
                    r=20*T*ell(T)
                    charge=lambda s:(s/r)**2*(ell(s)+1+np.log(r/s))
                    total=0.
                    level=1
                    while level<T:
                        total+=level*charge(-(-T//level))
                        level*=2
                    val=total/charge(T)
                    assert val<13 and radius<=np.sqrt(2)*T/D
                    yield D,group,gap,remaining,T,ratio,radius*D/T,val

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    for f in [spin,phase,dual,freq,star,product,prefix]:
        store(f.__name__,f(),a.save)
