"""Direct summation test for the two unconditioned cells in Section 15."""
from pathlib import Path
import sys
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0,str(Path(__file__).resolve().parent))
from finite import X,Y,Z,I,kron,n2

def thermal(e,U,ax,by,beta,t):
    w=np.exp(-beta*e)
    weights=w/w.sum()
    a=(U.conj().T@ax@U)*np.exp(1j*t*(e[:,None]-e[None,:]))
    b=U.conj().T@by@U
    return w.sum(), n2((a@b-b@a)*(weights[:,None]*weights[None,:])**.25)**2

def test(alpha):
    n=4
    def cell(a,M):
        ops=[np.eye(4)]*n
        ops[a]=M
        return kron(ops)
    left,right=np.kron(Z,I),np.kron(I,Z)
    Q=[cell(i,left+right) for i in range(n)]
    D=[cell(i,left-right) for i in range(n)]
    P=[cell(i,np.kron(X,X)+np.kron(Y,Y)) for i in range(n)]
    H=sum(.17*P[i]+.06*D[i] for i in range(n))
    # Add exchange, noncommuting dense links and a nearest-cell dynamical residual.
    for a in range(n):
        for b in range(a+1,n):
            eta=.22*(-1)**a
            zeta=.16*(-1)**(a+b)
            H+=.18*(b-a)**(-alpha)*(Q[a]@Q[b]+eta*D[a]@Q[b]+zeta*Q[a]@D[b])
            if b==a+1:H+=.035*D[a]@D[b]
    assert all(n2(H@q-q@H)<1e-10 for q in Q)
    assert n2(H@P[0]-P[0]@H)>.1
    A=cell(0,np.kron(X,I))
    B=cell(n-1,np.kron(I,Y))
    assert n2(A@Q[0]-Q[0]@A)>1 and n2(B@Q[-1]-Q[-1]@B)>1
    e,U=eigh(H)
    sub=[]
    for i in (-2,0,2):
        for j in (-2,0,2):
            a=np.where((Q[1].diagonal()==i)&(Q[2].diagonal()==j))[0]
            block=np.ix_(a,a)
            vals,R=eigh(H[block])
            sub.append((vals,R,A[block],B[block]))
    error=0.
    worst_wrong=0.
    for beta in (.3,1.5,4.):
        for t in (.5,2.,5.):
            Z0,exact=thermal(e,U,A,B,beta,t)
            terms=[thermal(*v,beta,t) for v in sub]
            assert abs(sum(z for z,_ in terms)/Z0-1)<1e-10
            mixed=sum((z/Z0)*s for z,s in terms)
            error=max(error,abs(mixed-exact))
            # Replacing the correct thermal weights by equal weights is deliberately wrong.
            worst_wrong=max(worst_wrong,abs(sum(s for z,s in terms)/len(sub)-exact))
    assert error<1e-9 and worst_wrong>1e-6
    print(f'alpha={alpha:.3f} sectors={len(sub)} max_abs_error_squared_norm={error:.4g} equal_weight_error={worst_wrong:.4g}')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for a in (2.01,2.25,2.5,2.85):test(a)
    print("PASS 36 full-vs-sector thermal comparisons on 8 qubits with charge-changing probes")
