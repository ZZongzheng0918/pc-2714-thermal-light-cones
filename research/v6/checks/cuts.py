"""Independent finite checks for the spatial arguments in sections 8 to 10."""
from itertools import product
from math import sqrt
import numpy as np

def scan(L):
    chosen=[]
    i=0
    while i<len(L):
        if not L[i]:
            i+=1
        else:
            chosen.append(i)
            i+=2*L[i]
    return chosen

n=0
for labels in product([0,1,2,4],repeat=9):
    starts=scan(labels)
    marks=set(i for i,x in enumerate(labels) if x)
    covered=set()
    cols=set()
    for b in starts:
        L=labels[b]
        win=set(range(b,b+2*L))
        recv=set(range(b+L,b+2*L))
        assert covered.isdisjoint(win) and cols.isdisjoint(recv)
        covered.update(win)
        cols.update(recv)
    assert marks<=covered
    assert len(marks)<=2*sum(labels[i] for i in starts)
    n+=1
print("PASS greedy window scan on",n,"marked-scale assignments")

rng=np.random.default_rng(2714)
cnt=0
for rep in range(3):
    length=16
    alpha=2.17
    i,j=np.indices((length,length))
    C=np.triu(rng.choice([-1.,1.],(length,length))/np.maximum(j-i,1.)**alpha,k=1)
    for b in range(0,10):
        U=np.array(list(product([-1.,1.],repeat=b+1)))
        def exact(M):
            if M.size==0:
                return 0.
            return np.linalg.norm(U@M,axis=1).max()
        norms={}
        for L in [1,2,4,8]:
            M=C[:b+1,b+L:b+2*L]
            bound=0.
            for v in range(b+1,0,-L):
                block=M[max(v-L,0):v,:]
                if block.size:
                    bound+=sqrt(block.shape[0])*np.linalg.norm(block,2)
            norms[L]=exact(M)
            assert norms[L] <= bound+1e-12
        for gap in range(1,length-b):
            D=exact(C[:b+1,b+gap+1:])
            upper=sum(d for L,d in norms.items() if 2*L>gap)
            assert D<=upper+1e-12
            cnt+=1
print("PASS exact cube norms, block bounds and deletion of columns on",cnt,"buffers")

# Spatial weighting with arbitrary nonnegative arrays, including very rare large entries.
for r in range(1,70):
    W=rng.lognormal(sigma=4,size=(r,r+7))
    Q=np.zeros(r)
    for b in range(r):
        for j in range(b+1,r+7):
            Q[b:j]+=(j-b)*W[b,j]
    slopes=1/(1+Q)
    f=np.pad(np.cumsum(slopes),(1,6),mode="edge")
    f[0]=0
    cost=sum(W[b,j]*(f[j]-f[b])**2 for b in range(r) for j in range(b+1,r+7))
    square=Q@slopes**2
    assert cost<=square+1e-10 and square<=slopes.sum()+1e-10
print("PASS weighted spatial bound at 69 distances")
