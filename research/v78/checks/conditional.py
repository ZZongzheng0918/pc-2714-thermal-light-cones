"""Finite conditional-entropy and signed-energy tests, independent of the scans.

Eight-site boundary windows plus an exterior X tag on site 3.
The compression is computed with every bond; no infinite-tail estimate is used.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,tensor,X,Y,Z,I
n=9
d=2**n
idx=np.arange(d)
bits=np.array([1.-2*((idx>>(n-1-i))&1) for i in range(n)])
h=.73
H=np.diag(sum(bits[j]*bits[k]/(j-k)**2.5 for j in range(n) for k in range(j)))
for j in range(n):
    H[idx,idx^(1<<(n-1-j))]=h
w,G=np.linalg.eigh(H)
A=tensor([I,I,I,(I+X)/2,I,I,I,I,I]).real
C=tensor([X]*6+[Y,I,I])
src=tensor([Y]+[I]*8)
B=2*np.hypot(h,sum(r**-2.5 for r in range(1,n)))
assert abs(norm(H@src-src@H,2)-B)<1e-9
up=np.array([1.,0.])
plus=np.array([1.,1.])/np.sqrt(2)
z=np.linalg.eigh((h*X+(1+2**(-2.5))*Z).real)[1][:,-1]
p=tensor([up,up,up,plus,up,up,z,up,up])
P=np.outer(p,p)
Q=A-P
gain=(p@(H-C@H@C)@p).real
assert gain>B and norm(A@p-p)<1e-10
# A product of local Pauli flips. Use a deterministic choice from the
# simulated states, including identity, maximizing the compressed mass.
from itertools import product
vectors=np.array([tensor([up[::-1] if b else up for b in q[:3]]+
                         [plus]+[up[::-1] if b else up for b in q[3:5]]+
                         [z[::-1] if q[5] else z]+[up[::-1] if b else up for b in q[6:]])
                  for q in product([0,1], repeat=8)])
for beta in (.12,.61,1.3):
    a=np.exp(-beta*(w-min(w)))
    a=a/a.sum()
    Om=(G*np.sqrt(a))@G.T
    Gm=Om@Om
    m=np.trace(A@Gm)
    probs=((vectors@Om)**2).sum(axis=1)
    flip=int(probs.argmax())
    assert max(probs)>=m/256-1e-9
    q=list(product([0,1],repeat=8))[flip]
    shift=sum(bit<<(n-1-site) for bit,site in zip(q,[0,1,2,4,5,6,7,8]))
    V=np.eye(d)[idx^shift]
    K=P@V@A
    T=Q@V@A
    sig=(K@Gm@K.T+T@Gm@T.T)/m
    val=np.linalg.eigvalsh(sig)
    r=val[val>1e-15]
    entropy=r@np.log(r)-np.diag(G.T@sig@G)@np.log(a)
    rhs=-np.log(m)+beta/m*sum(np.vdot(J@Om,(H@J-J@H)@Om).real for J in (K,T))
    assert entropy<=rhs+1e-8
    time=1+.3*beta
    U=(G*np.exp(1j*time*w))@G.T
    C1=np.exp(.3j)*U@src@dag(U)
    D=C1-C
    F=A@dag(D)@D@A/4
    q0=np.trace(Gm@F).real
    test=np.trace(sig@F).real
    slack=entropy+np.log(m)+np.log(2)-test*np.log(m/q0)
    assert slack>=-1e-8
    W=K@Om
    pair=np.vdot(D@W,H@(C1+C)@W-(C1+C)@W@H).real
    assert pair>=(gain-B)*norm(W)**2-1e-8
    assert abs(4*q0-norm(D@A@Om)**2)<1e-8
    print("conditional",beta,"margin",round(gain-B,7),"entropy slack",round(slack,7),
          "energy pairing",round(pair,7))
