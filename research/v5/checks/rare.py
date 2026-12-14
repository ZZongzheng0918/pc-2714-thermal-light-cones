"""Direct matrix-unit checks and asymptotic diagnostics for the extended inputs."""
from itertools import product
import math
import numpy as np

def cells(m,alpha):
    L=math.ceil(math.sqrt(m))
    d=np.arange(1.,2*m+1)**(-alpha)
    # Tail sums avoid cancellation at large m.
    tail=d[::-1].cumsum()[::-1]
    idx=np.arange(m)
    b=tail[:m]-tail[m:]
    b[:L-1]=0
    j=idx+1
    D=np.linalg.norm(j*b)
    return L,b,D,.11*j*b/D

def onecell(m,alpha,beta):
    # Compare the formula with a direct conditional average over all 2^(2m)
    # basis states of one cell, using the flip permutation as the only branch.
    L,b,D,angle=cells(m,alpha)
    A=np.array(list(product([-1,1],repeat=m)),dtype=float)
    j=np.arange(m)[None,:]
    C=(np.arange(1,m+1)[:,None]+j)**(-alpha)
    C[:,:L-1]=0
    E=A@C@A.T
    rho=np.exp(-beta*E)
    rho/=rho.sum()
    selected=(A[:,0:1]==A).all(axis=1)
    prob=rho[selected].sum()
    mu=rho[selected]/prob
    flip=np.where(selected)[0][::-1]
    # Row input is the sending string. Column input is the receiving string.
    values=np.exp(-1j*A[selected,:1]*(A@angle)[None,:])
    def cost(t):
        z=values*np.exp(1j*t*(E[flip]-E[selected]))
        ans=0.
        for k in range(m):
            shape=(2,2**k,-1)
            w=mu.reshape(shape)
            c=z.reshape(shape)
            cond=(w*c).sum(axis=2)/w.sum(axis=2)
            ans+=(w*np.abs(c-cond[:,:,None])**2).sum()
        return ans
    def formula(t):
        q=1-(np.sin(angle+2*t*b)/np.cosh(beta*b))**2
        return np.sum(1-np.cumprod(q[::-1]))
    err=max(abs(cost(t)-formula(t)) for t in [0.,.01,.3,1.25])
    assert err<1e-11
    return err

def full(alpha,beta):
    # Exhaustively verify the global prefix formula with two cells, one tag.
    # No construction of a dense 2^13 by 2^13 matrix is needed.
    m=3
    K=2
    n=1+2*m*K
    bits=np.arange(1<<n)
    spin=1.-2*((bits[:,None]>>np.arange(n-1,-1,-1))&1)
    L,b,D,theta=cells(m,alpha)
    weights=(np.arange(1,m+1)[:,None]+np.arange(m)[None,:])**(-alpha)
    weights[:,:L-1]=0
    energy=np.zeros(len(bits))
    perm=bits^(1<<(n-1))
    phase=np.ones(len(bits),complex)
    chosen=np.zeros(len(bits),bool)
    for k in range(K):
        start=1+2*m*k
        U=spin[:,start:start+m][:,::-1]
        V=spin[:,start+m:start+2*m]
        energy+=((U@weights)*V).sum(axis=1)
        rare=np.all(U==U[:,:1],axis=1)
        take=rare & (~chosen)
        perm[take]^=((1<<m)-1)<<(n-start-m)
        phase[take]=np.exp(-1j*U[take,0]*(V[take]@theta))
        chosen|=rare
    rho=np.exp(-beta*energy)
    rho/=rho.sum()
    assert np.all(perm[perm]==bits) and np.max(abs(phase*phase[perm]-1))<1e-13
    assert np.all(perm!=bits)
    def cost(t):
        z=phase*np.exp(1j*t*(energy[perm]-energy))
        ans=0.
        for k in range(1,n):
            r=n-k
            valid=((bits^perm)&((1<<r)-1))==0
            labels=(bits[valid]>>r)*(1<<k)+(perm[valid]>>r)
            den=np.bincount(bits>>r,weights=rho)
            pairs,u=np.unique(labels,return_inverse=True)
            amp=rho[valid]*z[valid]
            sums=np.bincount(u,weights=amp.real)+1j*np.bincount(u,weights=amp.imag)
            ans+=1-np.sum(np.abs(sums)**2/den[pairs>>k])
        return ans
    def prediction(t):
        q=1-(np.sin(theta+2*t*b)/np.cosh(beta*b))**2
        return np.sum(1-np.cumprod(q[::-1]))*rho[chosen].sum()
    error=max(abs(cost(t)-cost(0)-prediction(t)+prediction(0)) for t in [.2,1.,2.5])
    assert error<1.e-10
    return error

def asymptotic(alpha,m,beta=1.5):
    L,b,D,theta=cells(m,alpha)
    T=.025*L**(alpha-1.5)
    # The multiplicative selection probability is omitted in this conditional speed.
    v=[]
    for t in [0.,T*.5,T]:
        phase=theta+2*t*b
        assert phase@phase<.125
        q=1-(np.sin(phase)/np.cosh(beta*b))**2
        w=2*np.sin(2*phase)*b/(np.cosh(beta*b)**2*q)
        speed=np.cumprod(q[::-1])@np.cumsum(w[::-1])
        assert speed>.10*D
        v.append(speed)
    return T,D,min(v)/D
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    As=[2.05,2.25,2.5]
    Bs=[0.,.1,1.,4.]
    e1=max(onecell(m,a,b) for m in range(3,9) for a in As for b in Bs)
    e2=max(full(a,b) for a in As for b in Bs)
    print(f'PASS 72 one-cell comparisons max error {e1:.4g}')
    print(f'PASS 12 full 13-qubit first-selection tests max error {e2:.4g}')
    print('alpha  m         T        D_m    min(speed/D_m)')
    for a in As:
        for m in [64,256,1024,4096,16384,65536,262144]:
            T,D,r=asymptotic(a,m)
            print(f'{a:.2f} {m:7d}  {T:7.4f}  {D:8.4f}  {r:.5f}')
    print('PASS 63 conditional speed checks')
