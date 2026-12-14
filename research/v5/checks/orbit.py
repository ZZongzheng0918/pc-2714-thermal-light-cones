"""Finite exploratory probe for (15). No uniform constant is inferred."""
import numpy as np
from scipy.linalg import eigh
from scipy.integrate import cumulative_trapezoid
from math import log2

def diag(n):
    return 1.-2*((np.arange(1<<n)[:,None]>>np.arange(n-1,-1,-1))&1)

def evaluate(n,a,beta,kind,pauli):
    rng=np.random.default_rng(1881+n)
    dim=1<<n
    spins=diag(n)
    powers=np.arange(1,n+1,dtype=float)**(-a)
    mat=np.zeros((n,n))
    for j in range(1,n):
        mat[:j,j]=powers[j-1::-1]
        if kind=='random':mat[:j,j]*=rng.choice([-1.,1.],size=j)
    diagH=np.sum((spins@mat)*spins,axis=1)+.12*spins.sum(axis=1)
    H=np.diag(diagH)
    ii=np.arange(dim)
    for i in range(n):
        field={'diagonal':0.,'dense':.84,'random':rng.uniform(-1.,1.)}[kind]
        H[ii,ii^(1<<(n-i-1))]=field
    e,V=eigh(H)
    g=np.exp(-beta*e)
    rho=(V*(g/g.sum()))@V.T
    assert np.linalg.norm(rho-rho.T)<1e-10
    probe=V.T@(V[ii^(1<<(n-1))] if pauli=='X' else spins[:,0:1]*V)
    delta=e[:,None]-e[None,:]
    r=n-1
    scales=2**np.arange(int(log2(r))+1)
    cache=[]
    for m in range(n-1):
        d=1<<(m+1)
        k=dim//d
        red=np.einsum('iaja->ij',rho.reshape(d,k,d,k))
        s=diag(m+1)@mat[:m+1,m+1:]
        weights=[]
        for L in scales:
            mask=(np.arange(1,n-m)>=L)&(np.arange(1,n-m)<2*L)
            block=s[:,mask]
            weights.append(block)
        cache.append((d,k,red,np.linalg.inv(red),weights))
    def sample(t):
        Xt=(V@(np.exp(1j*t*delta)*probe))@V.T
        Xrho=Xt@rho
        prev=np.zeros((1,1),complex)
        C=np.zeros(len(scales))
        total=0.
        for d,k,red,inv,S in cache:
            cur=np.einsum('iaja->ij',Xrho.reshape(d,k,d,k))@inv
            Q=cur-np.kron(prev,np.eye(2))
            total+=np.vdot(Q,Q@red).real
            for l,block in enumerate(S):
                for v in block.T:
                    comm=Q*(v[:,None]-v[None,:])
                    C[l]+=np.vdot(comm,comm@red).real
            prev=cur
        res=Xt-np.kron(prev,np.eye(2))
        total+=np.vdot(res,res@rho).real
        assert abs(total-1)<1e-9
        return C*scales**(2*a-2)
    times=np.linspace(0,r,129)
    C=np.array([sample(t) for t in times])
    assert np.linalg.norm(C[7]-sample(-times[7]))<1e-9
    if kind=='diagonal':
        assert np.max(C*scales)<=4+1e-7
    A=cumulative_trapezoid(C,times,axis=0,initial=0)
    A2=cumulative_trapezoid(C[::2],times[::2],axis=0,initial=0)
    gamma=a-2
    denom=times[:,None]*scales[None,:]**gamma+scales[None,:]**(2*a-3)
    ratio=A/denom
    diff=np.max(abs(ratio[::2]-A2/denom[::2]))
    t_idx,l_idx=np.unravel_index(np.argmax(ratio),ratio.shape)
    print(f'n={n} alpha={a:g} beta={beta:g} case={kind:8} probe={pauli} max_ratio={ratio.max():.6f} L={scales[l_idx]} T={times[t_idx]:.4f} mesh_delta={diff:.5f} nonlocal_ratio={ratio[:,1:].max():.6f} peak_C={" ".join(format(c,".4f") for c in C.max(axis=0))}')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for n in (5,7,8):
        for a in (2.05,2.3,2.5):
            for kind in ('diagonal','dense','random'):
                evaluate(n,a,.06,kind,'X')
                if kind!='diagonal':evaluate(n,a,.06,kind,'Z')
    print('PASS 45 finite cases. Ratios are sampled, not bounds on the continuous problem.')
