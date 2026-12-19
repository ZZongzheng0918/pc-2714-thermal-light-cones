"""Integer certificate testing the 5/8 partial-sum comparison at h=J=1.
The verifier uses only the Python standard library.  A numerical eigensolver
is used only by the optional generator.
"""
import sys,csv,math,itertools,os
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key]="1"
Q=10**12
N=17
def rotations(x):
    for i in range(N):
        yield x
        x=(x>>1)+((x&1)<<(N-1))
def info():
    assert N==17
    # Build orbits by exhaustion. No assumption of a lowest eigenvalue
    # occurring in a given symmetry sector is required.
    orbits={}
    label=[]
    size=[]
    for x in range(1<<N):
        if x not in orbits:
            o=set(rotations(x))
            assert min(o)==x
            for y in o:
                assert y not in orbits
                orbits[y]=len(label)
            label.append(x)
            size.append(len(o))
    assert sum(size)==1<<N
    diag=[]
    adjacency=[]
    for x in label:
        D=0
        for r in range(1,N//2+1):
            a=math.isqrt((Q*Q)//(r**5))
            assert a*a*r**5<=Q*Q<(a+1)**2*r**5
            y=(x>>r)|((x&((1<<r)-1))<<(N-r))
            D+=a*(N-2*(x^y).bit_count())
        diag.append(D)
        adjacency.append(Counter(orbits[x^(1<<i)] for i in range(N)))
    for i,nb in enumerate(adjacency):
        assert sum(nb.values())==N
        for j,c in nb.items():
            assert size[i]*c==size[j]*adjacency[j][i]
    return label,size,diag,adjacency
def det(A):
    assert len(A)==3
    return sum((1 if (i-j)%3==2 else -1)*A[0][i]*A[1][j]*A[2][k]
               for i,j,k in itertools.permutations(range(3)))
def make(fn):
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import eigsh
    label,size,diag,adj=info()
    dim=len(size)
    triplets=[(i,i,d/Q) for i,d in enumerate(diag)]
    for i,row in enumerate(adj):
        triplets.extend((i,j,c*math.sqrt(size[i]/size[j])) for j,c in row.items())
    a,b,c=zip(*triplets)
    H=coo_matrix((c,(a,b)),shape=(dim,dim)).tocsr()
    e,W=eigsh(H,k=3,which="LA",v0=np.random.default_rng(23).normal(size=dim),tol=1.e-14)
    print("trial energies",e)
    W=W[:,::-1]/np.sqrt(size)[:,None]
    if W[0,0]<0:W[:,0]*=-1
    with open(fn,"x",encoding="utf8",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(["bits","u","v","w"])
        for i,x in enumerate(label):
            w.writerow([x]+[round(float(y)*10**18) for y in W[i]])
def verify(fn):
    label,size,diag,adj=info()
    with open(fn,encoding="utf8") as inp:
        r=csv.reader(inp)
        assert next(r)==["bits","u","v","w"]
        rows=[list(map(int,z)) for z in r]
    assert [z[0] for z in rows]==label and all(len(z)==4 for z in rows)
    v=[z[1:] for z in rows]
    assert all(z[0]>0 for z in v)
    u=[[diag[i]*z[k]+Q*sum(count*v[j][k] for j,count in adj[i].items())
        for k in range(3)] for i,z in enumerate(v)]
    def cross(X):
        return [[sum(c*z[i]*y[j] for c,z,y in zip(size,v,X)) for j in range(3)] for i in range(3)]
    G=cross(v)
    A=cross(u)
    assert det(G)>0
    # Exact trace of G^{-1} A by column replacement.
    tr=0
    for k in range(3):
        B=[[A[i][j] if j==k else G[i][j] for j in range(3)] for i in range(3)]
        tr+=det(B)
    floorGap=F(diag[0]-max(z for z in diag[1:-1]),Q)
    # All classical diagonals differ from the exact ones by at most err.
    err=F(N*(N//2),Q)
    top=max(F(t[0],Q*s[0]) for t,s in zip(u,v))+err
    top3=F(tr,Q*det(G))-3*err
    D3=floorGap-2*err
    assert D3>0
    ratio=(3*top-top3)/D3
    print("Verified orbits",len(rows),"upper",float(top),"lower",float(top3),
          "classical",float(D3),"gap sum",float(3*top-top3),"ratio",float(ratio))
    assert 3*top-top3<F(31421,10000) and D3>F(52585,10000)
    assert ratio<F(3,5)
if __name__=="__main__":
    fn=Path(__file__).resolve().parents[1]/"records"/"orbit17.csv"
    if len(sys.argv)>1 and sys.argv[1]=="generate":make(fn)
    verify(fn)
