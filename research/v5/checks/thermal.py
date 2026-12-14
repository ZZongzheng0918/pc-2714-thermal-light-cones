"""Exact finite matrix checks for the Gibbs prefix argument."""
import numpy as np
from scipy.linalg import eigh
from functools import reduce

I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
N=np.linalg.norm

def on(n,i,U):
    return reduce(np.kron,[U if k==i else I for k in range(n)])

def test(seed,alpha,beta):
    n=5
    rng=np.random.default_rng(seed)
    obs=lambda:sum(a*m for a,m in zip((lambda v:v/N(v))(rng.normal(size=3)),[X,Y,Z]))
    H=sum(on(n,i,obs())*rng.uniform(.3,.7) for i in range(n))
    bonds=[]
    for i in range(n):
        for j in range(i+1,n):
            A,B=on(n,i,obs()),on(n,j,obs())
            c=rng.uniform(-1,1)*(j-i)**(-alpha)
            H+=c*A@B
            bonds.append((i,j,c,A,B))
    e,V=eigh(H)
    def op(z):return (V*z)@V.conj().T
    p=np.exp(-beta*e)
    p/=sum(p)
    rho,rinv=op(p),op(1/p)
    def proj(m,O):
        l=2**(m+1)
        r=2**n//l
        def ptr(U):return np.einsum('iaja->ij',U.reshape(l,r,l,r))
        return np.kron(np.linalg.solve(ptr(rho).T,ptr(O@rho).T).T,np.eye(r))
    def scalar(A,B):return np.trace(A.conj().T@B@rho)
    def tau(t,O):
        U=op(np.exp(1j*e*t))
        return U@O@U.conj().T
    def comm(A,B):return A@B-B@A
    def delta(m,O):return proj(m,O)-proj(m-1,O)
    a=on(n,3,X)
    b=on(n,3,Y)
    W=on(n,4,X)
    cut=1
    # Check the order of the noncommutative partial trace identity.
    J=proj(cut,W@comm(a,b))
    K=proj(cut,W@b@(rho@a@rinv-a))
    ordered=N(J-K)
    wrong=N(J-proj(cut,(rho@a@rinv-a)@W@b))
    assert ordered<2e-10
    T=on(n,0,Z)+.7*on(n,1,X)@on(n,3,Y)+.2*on(n,4,Y)
    t,U=eigh(T)
    O=(U*np.exp(.27*t))@U.conj().T
    expect=lambda A:np.trace(rho@A)
    D=lambda A:expect(A@O)/expect(O)-expect(A)
    ap=rho@a@rinv
    defect=abs(D(W@comm(a,b))-D(W@b@(ap-a))-expect(W@b@comm(O,ap))/expect(O))
    assert defect<1.e-10
    A=on(n,1,X)
    x,y=1,3
    def layer(m,Q):return proj(x,Q) if m==x else delta(m,Q)
    def pos(m):return min(m-x,y-x)
    def front(t):
        Q=tau(t,A)
        return sum(pos(m)*scalar(layer(m,Q),layer(m,Q)).real for m in range(x,n))
    clock=1.22
    Q=tau(clock,A)
    d=[None]+[layer(m,Q) for m in range(x,n)]
    rhs=0.
    cross=0.
    gram=0.
    for k in range(x+1,n):
        direct=np.zeros_like(A)
        factored=np.zeros_like(A)
        for m in range(x,k):
            gram=max(gram,abs(scalar(d[k],d[m])))
            direct+=(pos(k)-pos(m))*delta(k,1j*comm(H,d[m]))
            for i,j,c,E,G in bonds:
                if i<=m and j>=k:
                    factored+=(pos(k)-pos(m))*1j*c*comm(E,d[m])@delta(k,G)
        cross=max(cross,N(factored-direct))
        rhs+=2*scalar(d[k],factored).real
    step=1e-5
    drift=abs((front(clock+step)-front(clock-step))/(2*step)-rhs)
    assert gram<2e-11 and cross<2e-10 and drift<1.e-8
    print(f'beta={beta:.4f} alpha={alpha:.3f} KMS={ordered:.2e} wrong_order={wrong:.2e} tilt={defect:.2e} orth={gram:.2e} layer={cross:.2e} speed={drift:.2e}')
    return wrong
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    err=[test(27140+10*i+j,a,b) for i,a in enumerate((2.01,2.5,2.8)) for j,b in enumerate((0.,.005,.08,.3,.7))]
    assert max(err)>1e-4
    print('PASS 15 noncommuting systems, KMS ordering, tilted identity, layer factorization and front derivative')
