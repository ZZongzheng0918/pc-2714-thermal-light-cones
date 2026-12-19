"""Independent finite checks for the two-copy identity, energy sums and contractions."""
import os,sys,csv,itertools,math
for var in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[var]="1"
from pathlib import Path
import numpy as np
from scipy.linalg import eigh,expm,eigvalsh,svdvals
from fractions import Fraction as Fr

def certificate():
    nums=[1000,176,64,31,17,11,7,5]
    assert all(a*a*k**5<=1000**2 for k,a in enumerate(nums,1))
    assert 4*Fr(sum(nums),1000)>Fr(26,5)
    x=Fr(4,13)
    assert x+x*x/2/(1-x/3)<Fr(3,8)
    assert Fr(1,4)+Fr(3,8)*Fr(2,5)==Fr(2,5)
    assert Fr(31,20)-2*Fr(11,20)-5*Fr(1,12)==Fr(1,30)

def enumerate_rows(n,m):
    # Return the coefficients of the two partition sums, grouped by
    # the numbers of temporal and spatial edges in the two open types.
    edges=[(t*n+i,((t+1)%m)*n+i,t==m-1,True) for t in range(m) for i in range(n)]
    edges.extend((t*n+i,t*n+j,False,False) for t in range(m)
                 for i in range(n) for j in range(i))
    hist={}
    for labels in itertools.product(range(3),repeat=len(edges)):
        odd=0
        for q,(i,j,seam,temp) in zip(labels,edges):
            if q==1:odd^=(1<<i)|(1<<j)
        if odd:continue
        group=list(range(n*m))
        powers=[0]*4
        for q,(i,j,seam,temp) in zip(labels,edges):
            if q:
                a,b=group[i],group[j]
                if a!=b:group=[a if u==b else u for u in group]
                powers[(0 if temp else 2)+q-1]+=1
        bad=0
        for q,(i,j,seam,temp) in zip(labels,edges):
            if seam and q==1:bad^=1<<group[i]
        w=2**len(set(group))
        record=hist.setdefault(tuple(powers),[0,0,0])
        record[0]+=w
        if not bad:record[1]+=w
        if bad.bit_count()%2==0:record[2]+=w
    return hist

def verify_cylinders(n,m,h,a,hist):
    # Independent matrix calculation in the physical spin basis.
    spins=np.arange(1<<n)
    diag=np.zeros(1<<n)
    Z=1.-2.*((spins[:,None]>>np.arange(n))%2)
    for i in range(n):
        for j in range(i):diag+=Z[:,i]*Z[:,j]*(i-j)**(-2.5)
    M=np.ones((1,1))
    H=expm(a*h*np.array([[0.,1.],[1.,0.]]))
    for _ in range(n):M=np.kron(M,H)
    T=np.exp(.5*a*diag)[:,None]*M*np.exp(.5*a*diag)
    A=np.linalg.matrix_power(T,m)
    ratio=np.trace(A@A)/np.trace(A)**2
    kin=.5*math.log(1/math.tanh(a*h))
    z=np.array([math.sinh(2*kin),math.cosh(2*kin)-1,math.sinh(2*a),math.cosh(2*a)-1])
    total=sum(np.prod(z**np.array(k))*np.array(v) for k,v in hist.items())
    parity=total[2]/total[0]
    observed=total[1]/total[0]
    assert abs(observed-ratio)<2.e-12 and parity>=.5-1.e-10
    return [n,m,h,a,ratio,observed,parity]
def matrix_setup(n,h):
    size=1<<n
    rows=np.arange(size)
    bonds=[((1<<i)|(1<<j),min(i-j,n-i+j)**(-2.5)) for i in range(n) for j in range(i)]
    odds=np.array([[(x&f).bit_count()%2 for x in rows.tolist()] for f,w in bonds],dtype=float)
    weights=np.array([w for f,w in bonds])
    D=2*weights@odds
    H=np.diag(D)
    for i in range(n):H[rows,rows^(1<<i)]-=h
    return D,H,weights,odds
def verify_columns(n,h):
    D,H,w,odd=matrix_setup(n,h)
    m=len(D)
    j=np.arange(m)
    flip=j[:,None]^j[None,:]
    A=(-1.)**np.array([i.bit_count() for i in j.tolist()])[j&j[:,None]]
    gi=np.zeros(m)
    site=np.array([(j>>i)%2 for i in range(n)])
    for step in range(160):
        f=-2*(odd*gi)@A
        b=-(w@(np.expm1(f)-f))@A/m
        x=-b
        x[0]=x[-1]=0
        x[(1<<np.arange(n))]+=h
        x[1:-1]/=D[1:-1]
        res=np.max(abs(x-gi))
        gi=x
        if res<1.e-14:break
    assert res<1.e-11
    G=gi[flip]
    S=expm(G)
    K=np.linalg.solve(S,H@S)
    assert max(abs(K[1:-1,0]))<1.e-10
    b=K[0,0]-abs(K[-1,0])
    left=K.diagonal()-np.sum(abs(K-np.diag(K.diagonal())),axis=0)
    E=eigvalsh(H)
    assert abs(E[0]-b)<1.e-9
    slack=(left[1:-1]-b)/D[1:-1]
    cost=(site@(D*abs(gi))).max()
    assert np.min(slack)>.625 and cost<.4
    ratio=np.min(np.cumsum(E-E[0])[2:]/np.cumsum(np.sort(D))[2:])
    assert ratio>=min(slack)-1.e-8
    return [n,h,step+1,res,cost,min(slack),ratio]
def unitary(n,rng):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
def trial(n,rng):
    # Old parts, each of dimension 2^n, start independent.  The middle
    # gains one qubit on each side.  It is coupled coherently at each step.
    k=2**n
    Y=np.outer(unitary(k,rng)[0],unitary(k,rng)[0])
    for step in range(1,n):
        a=2**(n-step+1)
        Y=np.einsum("ab,bic,dc->aid",unitary(a,rng),Y.reshape(a,-1,a),
                    unitary(a,rng),optimize=True)
        a//=2
        M=unitary(4**step,rng)
        Y=np.einsum("ij,ajb->aib",M,Y.reshape(a,-1,a),optimize=True)
        G=np.einsum("aib,cid->abcd",Y,Y.conj())
        left=np.einsum("abcb->ac",G)
        right=np.einsum("abad->bd",G)
        assert np.linalg.norm(G.reshape(a*a,a*a)-np.kron(left,right))<1.e-10
        u=unitary(4**step,rng)[0]
        v=np.einsum("i,aib->ab",u.conj(),Y)
        assert sum(svdvals(v))<=1.+1.e-10
    return True
def generate(big):
    certificate()
    rows=[]
    for n,m in ([(1,3),(1,5),(2,2),(2,3),(2,4)] if big else [(2,3)]):
        hist=enumerate_rows(n,m)
        for h,a in itertools.product((.1,.25,.63,1.,1.25),(.03,.1,.27,.5,1.2)):
            rows.append(verify_cylinders(n,m,h,a,hist))
    cols=[verify_columns(n,h) for n in range(3,10 if big else 7) for h in (.05,.1,.2,.25)]
    rng=np.random.default_rng(20261219)
    trials=sum(trial(n,rng) for n in range(2,6 if big else 4) for _ in range(16))
    print("Two-copy identities",len(rows),"near-edge transforms",len(cols),"moving cuts",trials)
    return rows,cols
if __name__=="__main__":
    rows,cols=generate(len(sys.argv)>1)
    if len(sys.argv)>1:
        for f,header,content in [("replica","n rows h tau ratio seam even",rows),
                                 ("columns","n h steps residual marked columnratio sumratio",cols)]:
            with (Path(sys.argv[1])/(f+".csv")).open("x",encoding="utf8",newline="") as out:
                w=csv.writer(out,lineterminator="\n")
                w.writerow(header.split())
                w.writerows(content)
