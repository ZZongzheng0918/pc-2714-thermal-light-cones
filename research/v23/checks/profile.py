"""Independent dense checks for a temperature ramp and the generating function.
Use one BLAS thread. All comparisons are finite-dimensional identities or inequalities.
"""
import os
for name in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[name]="1"
from pathlib import Path
import itertools,sys,csv
import numpy as np
from scipy.linalg import eigh,eigvalsh,svdvals
from scipy.special import logsumexp

def sample(n,h,beta,zeta,atten,w):
    l=n//2
    a=2**n
    r=np.arange(a)
    Z=1.-2.*((r[:,None]>>np.arange(n-1,-1,-1))%2)
    T=l+1
    u=np.maximum(l-np.arange(n),0)/T
    H,Hl,Hr,K=[np.zeros((a,a)) for _ in range(4)]
    cur=np.zeros((a,a),complex)
    b=np.zeros(n)
    def xx(i):
        return r^(1<<(n-1-i))
    for i in range(n):
        H[r,xx(i)]+=h
        (Hl if i<l else Hr)[r,xx(i)]+=h
        K[r,xx(i)]+=h*u[i]
        for j in range(n):
            if i==j:
                continue
            bond=abs(i-j)**(-2.5)
            cross=i<l<=j or j<l<=i
            g=bond*(atten if cross else 1.)
            z=(u[i]+u[j])/2*bond if i<l and j<l else 0.
            coeff=2*h*(u[i]*g-z)
            cur[r,xx(i)]+=-1j*Z[:,i]*Z[:,j]*coeff
            b[i]+=abs(coeff)
            if i<j:
                D=Z[:,i]*Z[:,j]
                H[r,r]+=g*D
                K[r,r]+=z*D
                if i<l and j<l:Hl[r,r]+=bond*D
                if i>=l and j>=l:Hr[r,r]+=bond*D
    assert np.max(abs(cur-1j*(K@H-H@K)))<1.e-10
    B=beta*(Hl+Hr)-zeta*Hl
    A=beta*H-zeta*K
    Av,Q=eigh(A)
    lz=logsumexp(-Av)
    def EA(t):
        return (Q*np.exp(t*(Av+lz)))@Q.T
    x=1.3
    value=logsumexp(eigvalsh(-A+x*cur))-lz
    budget=x*x*np.sum(b*b/(2*h*(beta-zeta*u)))
    assert -1.e-8<=value<=budget+1.e-8
    assert np.max(abs(eigvalsh(-A+x*cur)-eigvalsh(-A-x*cur)))<1.e-8
    # Simultaneous input eigenbasis, independent left and right factors.
    L=2**l
    R=2**(n-l)
    el,vl=eigh(Hl[::R,::R])
    er,vr=eigh(Hr[:R,:R])
    es=np.repeat(el,R)
    U=np.kron(vl,vr)
    prob=-(beta-zeta)*es-beta*np.tile(er,L)
    prob=np.exp(prob-logsumexp(prob))
    assert np.max(abs(U.T@B@U-np.diag((beta-zeta)*es+beta*np.tile(er,L))))<1.e-9
    q=.04
    s=-.025*w
    hv,W=eigh(H)
    def rot(t):
        return (W*np.exp(1j*t*hv))@W.T
    t=.78
    F=rot(t)
    trans=abs(U.T@F@U)**2*prob[None,:]
    assert abs(trans.sum()-1)<1.e-9
    mgf=np.sum(trans*np.exp(-2*s*(es[None,:]-es[:,None])))
    X0=U*(np.exp(-s*es)*np.sqrt(prob))
    X=F@X0
    exact=np.linalg.norm(np.exp(s*es)[:,None]*(U.T@X))**2
    assert abs(mgf-exact)<1.e-9
    kv,V=eigh(K)
    SK=(V*np.exp(s*kv))@V.T
    A1=EA(q)@SK
    inv=(V*np.exp(-s*kv))@V.T@EA(-q)
    assert np.max(abs(A1@inv-np.eye(a)))<1.e-9
    k=2/(1-2*q)
    d,M=eigh((A1@X)@(A1@X).conj().T)
    d=np.maximum(d,0)
    e=d**(k/2)
    e=e/e.sum()
    sigma=(M*e)@M.conj().T
    entropy=(e[e>0]@np.log(e[e>0]))+np.trace(sigma@A).real+lz
    rate=np.trace(sigma@A1@(1j*H)@inv).real
    flux=np.trace(sigma@cur).real
    assert entropy>=-1.e-8 and flux**2<=4*entropy*budget/x**2+1.e-8
    def f(t,q):
        p=2/(1-2*q)
        return np.log(np.sum(svdvals(EA(q)@SK@rot(t)@X0)**p))/p
    dt=.00001
    # Actual joint derivative, with the second tilt held fixed.
    dq=.002
    deriv=(f(t+dt,q-dq*dt)-f(t-dt,q+dq*dt))/(2*dt)
    diff=abs(deriv-rate+dq*entropy)
    assert diff<2.e-7
    # Check the full fixed-q conjugation remainder by a spectral divided difference.
    # For ad_A in its eigenbasis, [A,R] multiplies entry (i,j) by Av[i]-Av[j].
    gap=Av[:,None]-Av[None,:]
    imag=Q.T@(1j*H)@Q
    JJ=Q.T@cur@Q
    K0=np.exp(q*gap)*(imag+s*JJ)-(imag+(s-q*zeta)*JJ)
    def series(z):
        Z=np.zeros_like(z)
        from math import factorial
        for j in range(19):
            Z+=(s*q**(j+1)/factorial(j+1)-zeta*q**(j+2)/factorial(j+2))*z**j
        return Z
    RR=series(gap)*JJ
    assert np.max(abs(K0-gap*RR))<2.e-9
    skew=.5*(RR-RR.conj().T)
    M1=gap*skew
    assert np.max(abs(M1-M1.conj().T))<1.e-10
    t0=5.
    delta=logsumexp(eigvalsh(-np.diag(Av)+t0*M1))-lz
    cost=t0**2/2*np.max(abs(eigvalsh(skew@M1-M1@skew)))
    assert -1.e-8<delta<cost+1.e-8
    # Endpoint algebra with nonuniform commuting blocks.
    def pressure(y):
        return logsumexp(-beta*(es+np.tile(er,L))+zeta*es+y*(-.4*es))
    qi,qf=.06,.03
    m=es*(-.4)
    G=beta*(es+np.tile(er,L))-zeta*es
    az=G-zeta*m
    p0=pressure(0)
    pz=pressure(zeta)
    first=qi*logsumexp((qi*(az+pz)+s*m-2*qi*(G+p0))/qi)
    last=qf*logsumexp((-s*m-qf*(az+pz))/qf)
    assert abs(first-qi*(pz-2*p0+pressure(-zeta+s/qi)))<1.e-10
    assert abs(last-qf*(pressure(zeta-s/qf)-pz))<1.e-10
    return [n,h,beta,zeta,atten,w,b.max(),b@b,value,budget,entropy,flux,rate,diff,mgf]
COL="n h beta zeta atten w rowmax rowsquares logmgf price entropy flux rate residual workmgf".split()
def short_piece(h,zeta,w,atten):
    from scipy.linalg import expm
    # Seven sites. The marked cut is after site 2, the sender ends after site 5.
    n,l,cut=7,5,2
    N=2**n
    r=np.arange(N)
    u=np.minimum(1.,np.maximum(0.,(l-np.arange(n))/3))
    Z=1.-2.*((r[:,None]>>np.arange(n-1,-1,-1))%2)
    def gen(m,split=False,profile=False):
        H=np.zeros((N,N))
        v=u if profile else np.ones(n)
        for i in range(m):
            H[r,r^(1<<(n-1-i))]+=h*v[i]
            for j in range(i):
                if split and j<cut<=i:continue
                H[r,r]+=Z[:,i]*Z[:,j]*(i-j)**(-2.5)*(v[i]+v[j])*.5*(atten if j<l<=i else 1.)
        return H
    H,F=gen(n),gen(n,True)
    L,Lb=gen(l),gen(l,True)
    Kb=gen(l,True,True)
    s=-.045*w
    q=.073
    t=.09
    def twist(A,X):return expm(s*A)@X@expm(-s*A)
    Hs=twist(L,H)
    Fs=twist(Lb,F)
    assert np.linalg.norm(Hs-Hs.conj().T)>1.e-6
    def correction(t):return expm(1j*t*Hs)@expm(-1j*t*Fs)
    M=twist(Lb,expm(1j*t*F)@twist(-Lb,Hs-Fs)@expm(-1j*t*F))
    eps=1.e-5
    deriv=(correction(t+eps)-correction(t-eps))/(2*eps)
    assert np.max(abs(deriv-1j*correction(t)@M))<1.e-7
    # Restrict each generator first, then form the tilted correction.
    T0=gen(l-1)
    T1=gen(l-1,True)
    U=expm(1j*t*twist(T0,T0))@expm(-1j*t*twist(T1,T1))
    assert np.linalg.norm(U.conj().T@U-np.eye(N))<1.e-9
    # The discarded prefix cancels, including its trace normalization.
    A=.71*F-zeta*Kb
    def invweight(A,K,L):
        return expm(s*L)@expm(-s*K)@expm(-q*(A+logsumexp(-eigvalsh(A))*np.eye(len(A))))
    full=invweight(A,Kb,Lb)
    def right(X):
        f=2**cut
        d=2**(n-cut)
        return np.trace(X.reshape(f,d,f,d),axis1=0,axis2=2)/f
    small=invweight(right(A),right(Kb),right(Lb))
    assert abs(np.linalg.norm(svdvals(full),ord=1/q)-np.linalg.norm(svdvals(small),ord=1/q))<1.e-8
    return 1

def main():
    tests=sum(short_piece(*a) for a in itertools.product((.25,1.),(-.19,.19),(-.45,.45),(.41,1.)))
    print("Tilted cut identities",tests)
    grid=itertools.product(range(4,9),(.25,1.),(.71,2.),(-.19,.19),(.41,1.),(-.45,.45))
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
            wr=csv.writer(out,lineterminator="\n")
            wr.writerow(COL)
            for par in grid:
                wr.writerow(sample(*par))
    else:
        rows=[sample(*par) for par in grid if par[0]==5]
        print("Signed profile and work identities",len(rows))
if __name__=="__main__":main()
