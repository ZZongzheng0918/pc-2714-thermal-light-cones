"""Finite diagnostics for thermal path currents. No long-time inference from small sizes."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from math import sqrt,cos,sin,tanh,pi
from fractions import Fraction as Q
from functools import reduce
from scipy.integrate import solve_ivp
from scipy.linalg import expm
rng=np.random.default_rng(271417)
I=np.eye(2,dtype=complex)
X=np.array([[0.,1.],[1.,0.]],complex)
Y=np.array([[0.,-1j],[1j,0.]])
Z=np.diag([1.,-1.]).astype(complex)
tensor=lambda *v:reduce(np.kron,v)
norm=np.linalg.norm
dag=lambda a:a.conj().T
def spectral(H,f):
    w,U=np.linalg.eigh(H)
    return (U*f(w))@dag(U)
def power(G,a):
    return spectral(G,lambda w:np.maximum(0,w)**a)
def density(H,beta):
    e=spectral(H,lambda x:np.exp(-beta*x))
    return e/e.trace()
def unitary(H,t):
    return spectral(H,lambda x:np.exp(1j*x*t))
def action(H,t,M):
    U=unitary(H,t)
    return U@M@dag(U)
def turn(U,M):
    return U@M@dag(U)
def omega(H,beta):
    return power(density(H,beta),.5)
def lifted(n):
    return [tuple(tensor(*[P if i==j else I for i in range(n)]) for P in [X,Y,Z]) for j in range(n)]
def row(M,L):
    R=len(M)//L
    return M.reshape(L,R,L,R).transpose(1,0,2,3).reshape(R,-1)
def transport(F,K,beta):
    n = F.shape[0]
    def rhs(u,mat):
        vals,U = np.linalg.eigh(F+u*K)
        x = (beta/4.)*(vals[:,None]-vals[None,:])
        kernel = np.ones_like(x)
        np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
        G = U.dot(kernel*dag(U).dot(K).dot(U)).dot(dag(U))
        return (-beta/4.*G.dot(mat.reshape(n,n))).ravel()
    sol = solve_ivp(rhs,(0.,1.),np.eye(n,dtype=complex).ravel(),
                    rtol=1e-11,atol=1e-13)
    assert sol.success
    return sol.y[:,-1].reshape(n,n)


def tests():
    n=5
    ops=lifted(n)
    q=.093
    beta=.77
    h=.65
    alpha=2.25
    F=sum(h*o[0] for o in ops)
    J={(i,j):ops[i][2]@ops[j][2]/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    H=F+sum(J.values())
    a,c=1,3
    cutoff=lambda m:sum(B for (i,j),B in J.items() if i<m<=j)
    def basis(m):
        l=2**m
        r=2**(n-m)
        G=(sum(h*o[0] for o in ops[m:])+sum(B for (i,j),B in J.items() if i>=m))[:r,:r]
        S=transport(H-cutoff(m),cutoff(m),beta)
        U=np.column_stack([(S@np.kron(A,omega(G,beta))@dag(S)).ravel()
                          for A in np.eye(l*l).reshape(-1,l,l)])
        return np.linalg.qr(U)[0],density(G,beta)
    P0,_=basis(a)
    P,R=basis(c)
    def project(B,M):
        return (B@(dag(B)@M.ravel())).reshape(M.shape)
    def formula(M,q,K):
        k=1/(.5-q)
        A=power(R,-q)@row(M,2**c)
        V=A@dag(A)
        T=power(V,k/2)
        r=np.trace(T).real
        sig=T/r
        ev=np.maximum(0,np.linalg.eigvalsh(sig))
        ent=ev@np.log(np.maximum(ev,1e-250))-np.trace(sig@spectral(R,np.log)).real
        dM=1j*(K@M-M@K)
        deriv=np.trace(power(V,k/2-1)@power(R,-q)@row(dM,2**c)@dag(A)).real/r
        return np.log(r)/k,ent,deriv

    # Test a moving integral. Interpolate the weights, never the state.
    from scipy.integrate import quad_vec
    cache={i:basis(i)[1] for i in (1,2,3,4)}
    y=project(P0,ops[0][1]@omega(H,beta))
    y=y/norm(y)
    def calc(t):
        nonlocal R,c
        start=1.11+1.63*t
        width=2.05
        M=action(H,t,y)
        q=.094-.014*t
        out=np.zeros(6)
        for c,R in cache.items():
            a,b=np.clip((np.array([c,c+1])-start)/width,0,1)
            if b<=a:
                continue
            wt=b**5-a**5
            da=0 if a==0 else -1.63/width
            db=0 if b==1 else -1.63/width
            dw=5*(b**4*db-a**4*da)
            V=max((M,dag(M)),key=lambda m:formula(m,q,H)[0])
            f,d,r=formula(V,q,J[c-1,c])
            g=formula(V,q,cutoff(c)-J[c-1,c])[2]
            out+=np.array([wt*f,dw*f,wt*r,wt*g,-.014*wt*d,wt*abs(r)])
        return out
    S=.97
    pts=[(m-e)/1.63 for m in range(2,5) for e in (1.11,3.16)
         if 0<(m-e)/1.63<S]
    val,err=quad_vec(calc,0,S,points=pts,epsabs=2e-10,epsrel=1e-10)
    change=calc(S)[0]-calc(0.)[0]
    delta=abs(change-val[1:5].sum())
    print("moving band, full field and all bonds, 5 sites")
    print("change %.9g transport %.9g near %.9g far %.9g entropy %.9g unsigned %.9g error %.2e"
          %(change,*val[1:],delta))
    assert delta<2.e-8 and abs(val[2])<=val[5]+1.e-11
    # Time reversal exactly retraces a physical path at fixed weight.
    c=2
    R=cache[c]
    def pair(t):
        M=action(H,t,y)
        V=max((M,dag(M)),key=lambda m:formula(m,.08,H)[0])
        i=formula(V,.08,J[c-1,c])[2]
        return np.array([i,abs(i)])
    one=quad_vec(pair,0,.94,epsabs=1.e-9)[0]
    two=quad_vec(lambda t:pair(.94-t)*np.array([-1,1]),0,.94,epsabs=1.e-9)[0]
    print("reversal signed %.4g absolute %.6g"%tuple(one+two))
    assert abs(one[0]+two[0])<1.e-9 and one[1]+two[1]>1.e-7

def weights():
    peak=0.
    for n in (6,13,41,100):
        for k in (4,7,13):
            for _ in range(20):
                x=np.sort(rng.random(n))
                drops=rng.random(n)
                d=rng.random()
                # Integrate the ramp over points whose backward interval hits a drop.
                cost=((np.minimum(x+d,1)**k-x**k)@drops)
                budget=2**(k-1)*(d*((k*x**(k-1))@drops)+k*d**k*drops.sum())
                peak=max(peak,cost/budget)
                assert cost<=budget+1.e-12
    print("240 ramp inequalities, maximum ratio %.6g"%peak)

def mask():
    # The mask is defined on positive integers. At most one centre
    # contributes to a bond in each grid.
    for u in (.125,.25,.5):
        p=u+1
        gamma=(1+1/p)*.5
        z=.5*(1+1/(2*p*gamma-1))
        assert 1+z<2*p*gamma*z
        print("u %.3g gamma %.5g zeta %.5g entropy slack %.6g"%
              (u,gamma,z,2*p*gamma*z-1-z))
        for r in (1,3,9,17,64,137):
            l=1
            while 2*int(2**(gamma*l))<r:
                l+=1
            starts=np.arange(1,2**l+1)
            altered=np.zeros(len(starts),bool)
            for m in range(1,18):
                B=2**m
                center=((starts+B-1)//B)*B
                D=int(2**(gamma*m))
                altered |= (center<starts+r)&(starts>center-D)&(starts+r<=center+D)
            assert altered.sum()<=r
            assert np.all(altered<=( ((starts+2**l-1)//2**l)*2**l<starts+r ))
    print("18 density checks passed")

if __name__=="__main__":
    tests()
    weights()
    mask()
