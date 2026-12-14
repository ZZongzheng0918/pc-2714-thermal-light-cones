"""Small finite-volume diagnostics, with a separate exact commuting example."""
from pathlib import Path
import math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh, expm, svdvals

I=np.eye(2)
X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0.,-1j],[1j,0.]])
Z=np.diag([1.,-1.])
def kron(xs):
    result=np.array([[1.+0j]])
    for x in xs:
        result=np.kron(result,x)
    return result
def n2(a):return np.linalg.norm(a)
def op(a):return svdvals(a)[0]
def coordinates(H,b):
    E,U=eigh(H)
    def apply(f):return (U*f(E))@U.conj().T
    z=np.sum(np.exp(-2*b*E))
    return apply(lambda e:np.exp(-b*e))/np.sqrt(z),apply(lambda e:np.exp(-b*e/2))/z**.25
def bp(F,K,b):
    n=len(F)
    def rhs(u,s):
        D,U=eigh(F+u*K)
        d=(D[:,None]-D[None,:])*b/2
        f=np.divide(np.tanh(d),d,out=np.ones_like(d),where=d!=0)
        G=U@(f*(U.conj().T@K@U))@U.conj().T
        return (-b/2*G@s.reshape(n,n)).ravel()
    r=solve_ivp(rhs,(0,1),np.eye(n,dtype=complex).ravel(),rtol=3e-12,atol=1e-14,method='DOP853')
    assert r.success
    return r.y[:,-1].reshape(n,n)
def left_projection(terms,n,H,a,b):
    F=sum(t for i,j,t in terms if j<a or i>=a)
    S=bp(F,H-F,b)
    err=op(S@expm(-b*F)@S.conj().T-expm(-b*H))/op(expm(-b*H))
    assert err<1e-10
    l,r=2**a,2**(n-a)
    G_R=sum(t for i,j,t in terms if i>=a)[:r,:r]
    w=coordinates(G_R,b)[0]
    M=np.stack([(S@np.kron(m,w)@S.conj().T).ravel() for m in np.eye(l*l).reshape(l*l,l,l)],1)
    V,_=np.linalg.qr(M)
    return V@V.conj().T,err
def trial(n,alpha,beta,seed):
    b=beta/2
    rng=np.random.default_rng(seed)
    def random_pauli():
        v=rng.normal(size=3)
        return sum(t*m for t,m in zip(v/np.linalg.norm(v),[X,Y,Z]))
    terms=[]
    for i in range(n):
        for j in range(i,n):
            a=[I]*n
            a[i]=random_pauli()
            if j>i:a[j]=random_pauli()
            terms.append((i,j,kron(a)*rng.uniform(.3,1.)*max(1,j-i)**(-alpha)))
    H=sum(x[2] for x in terms)
    omega,quarter=coordinates(H,b)
    P=[]; err=[]
    for a in range(1,n):
        V,res=left_projection(terms,n,H,a,b)
        assert n2(V@omega.ravel()-omega.ravel())<1e-9
        assert op(V@V-V)<2e-12
        P.append(V); err.append(res)
    eye=np.eye(len(H)**2)
    U=expm(.53j*H)
    D=np.kron(U,U.conj())
    # Each split is tested at a nonzero time without replacing projections by a nesting.
    R,S=P[0],eye-P[-1]
    P1,P2=P[0],P[1]
    T=eye-P2
    a=op(S@D@D@R)
    rhs=op(S@D@P1)+op(T@D@R)+op(S@D@P2)*op((eye-P1)@D@R)+op(T@P1)
    assert a<=rhs+1e-11
    A=kron([X]+[I]*(n-1));B=kron([I]*(n-1)+[Y])
    At=U@A@U.conj().T
    C=At@B-B@At
    f=n2(quarter@C@quarter)
    assert f<=n2(C@omega)+1e-10
    # For the exact (unfiltered) last probe, the right multiplier has this order.
    right=expm(b*H)@B@expm(-b*H)
    assert n2(B@At@omega-At@omega@right+C@omega)<2e-8
    print(f'beta={beta:g} alpha={alpha:g} transport={max(err):.2e} defect={op(T@P1):.6g} '
          f'two_step={a:.6g} upper={rhs:.6g} thermal={f:.6g}')
def check_obstruction():
    for m in range(1,5):
        # The spectator buffer factors out. The right Gibbs vector is the identity.
        for alpha in (2.2,2.5,2.8):
            g=(3*m)**(-alpha)
            vals=np.array([m-2*j.bit_count() for j in range(2**m)])
            z=np.exp(2j*g*m*vals)
            measured=n2(z-np.mean(z))/np.sqrt(len(z))
            theory=math.sqrt(-math.expm1(2*m*math.log(math.cos(2*g*m))))
            assert abs(measured-theory)<1e-11
    print('PASS exact right-sector leakage on 12 commuting instances')
def scalar():
    for s in [1.001,1.01,1.1,1.25,1.499]:
        w=2**((1+s)/(2*s))
        th=1-(2/(1+.5*w**s))**(1/s)
        eta=(w**s-2*(1-th)**(-s))/2
        assert eta>0 and 0<th<.5
        M=max(1.,(1-2*th)**(-s)/eta)
        step=(M*th**(-2*s)/eta)**(1/s)
        for j in range(120):
            for q in (1.,1.1,10.,100.):
                z=M/(q*step)**s
                lhs=2*(1-th)**(-s)+th**(-2*s)*z+(1-2*th)**(-s)/(M*w**(s*j))
                assert lhs<=w**s+1e-12
    print('PASS 2400 scalar checks including s=1.001')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for j,b in enumerate([.25,1.,3.,6.]):trial(4,2.6+.08*j,b,2714+j)
    check_obstruction()
    scalar()
