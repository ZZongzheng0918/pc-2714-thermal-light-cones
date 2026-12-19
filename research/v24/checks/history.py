"""Measured conditional free energy on finite dressed projection paths.

No approximation of a thermodynamic limit is inferred. Run without arguments
for a short replay. The full study writes separate CSVs by parameter set.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","BLIS_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
from functools import lru_cache
import csv,itertools,math,sys,time
import numpy as np
from scipy.linalg import eigh,eigvalsh,cho_factor,cho_solve
from scipy.sparse import csr_matrix
from scipy.integrate import cumulative_simpson

@lru_cache(maxsize=24)
def chain(n,h):
    v=np.arange(1<<n)
    z=1-2*((v[:,None]>>np.arange(n-1,-1,-1))&1)
    D=np.zeros(len(v))
    for r in range(1,n):
        D+=(z[:,r:]*z[:,:-r]).sum(axis=1)*r**-2.5
    H=np.diag(D)
    for i in range(n):H[v,v^(1<<i)]=h
    return H,z

def gibbs(H,beta):
    e,Q=eigh(H,check_finite=False)
    p=np.exp(-beta*(e-e[0]))
    p/=p.sum()
    return (Q*p)@Q.T,(Q*np.sqrt(p))@Q.T,e,Q

def split(n,h,l):
    return np.kron(chain(l,h)[0],np.eye(1<<(n-l)))+np.kron(np.eye(1<<l),chain(n-l,h)[0])

def parity(H):
    a=len(H)//2
    return [H[:a,:a]+s*H[:a,a:][:,::-1] for s in (1,-1)]

def glue(P,Q):
    A=.5*(P+Q)
    B=.5*(P-Q)
    return np.block([[A,B[:,::-1]],[B[::-1],A[::-1,::-1]]])

def hs(X):
    return np.linalg.norm(X)

def flow(F,H,beta,order,segments):
    # Gauss collocation with Picard iteration. The divided difference is
    # continuous on the diagonal, also for repeated energies.
    p,Qw=np.polynomial.legendre.leggauss(order)
    poly=np.polynomial.legendre
    X=poly.legvander(p,order-1)
    weights=Qw/2
    C=np.stack([poly.legval(p,poly.legint(c,lbnd=-1)) for c in np.eye(order)]).T@np.linalg.inv(X)/2
    K=H-F
    I=np.eye(len(F))
    S=I
    for j in range(segments):
        G=[]
        for u in (j+(1+p)/2)/segments:
            e,V=eigh(F+u*K,check_finite=False,driver="evd")
            b=(beta/4)*(e[:,None]-e[None,:])
            f=np.divide(np.tanh(b),b,out=np.ones_like(b),where=b!=0)
            G.append((-beta/(4*segments))*V@((V.T@K@V)*f)@V.T)
        G=np.asarray(G)
        Z=G@S
        for k in range(32):
            temp=S+(C@Z.reshape(order,-1)).reshape(Z.shape)
            new=G@temp
            diff=hs(new-Z)/math.sqrt(len(F))
            Z=new
            if diff<3.e-14:break
        assert diff<1.e-11,diff
        S=S+(weights@Z.reshape(order,-1)).reshape(F.shape)
    return S

def rotate_factory(H,beta):
    parts=[eigh(M,check_finite=False,driver="evd") for M in parity(H)]
    low=min(min(e) for e,V in parts)
    g=[(V*np.exp(-beta*(e-low)))@V.T for e,V in parts]
    P=glue(*g)
    P/=np.trace(P)
    @lru_cache(maxsize=2)
    def prop(t):
        return glue(*[(V*np.exp(1j*t*e))@V.T for e,V in parts])
    return P,prop

def marginal(A,L):
    R=len(A)//L
    return np.trace(A.reshape(L,R,L,R),axis1=0,axis2=2)

class Cut:
    def __init__(self,n,l,h,beta,rho,order=8,segments=1):
        self.L=1<<l
        self.R=1<<(n-l)
        H=chain(n,h)[0]
        F=split(n,h,l)
        self.om=gibbs(chain(n-l,h)[0],beta)[1]
        self.xi=gibbs(chain(l,h)[0],beta)[1]
        # Validate transport against the exact Gibbs matrix. The interval
        # is split adaptively in the coupling variable if needed.
        for step in (segments,2*segments,4*segments):
            self.S=glue(*[flow(X,Y,beta,order,step) for X,Y in zip(parity(F),parity(H))])
            omega=self.insert(self.xi)
            omega/=hs(omega)
            self.err=hs(omega@omega-rho)
            self.steps=step
            if self.err<1.e-9:break
        assert self.err<1.e-8,self.err
        L,R=self.L,self.R
        G=self.S.T@self.S
        A=(G.reshape(L*R*L,R)@self.om).reshape(L,R,L,R)
        D=A.transpose(0,2,1,3).reshape(L*L,R*R)
        E=A.transpose(2,0,3,1).reshape(L*L,R*R)
        gram=(D@E.T).reshape(L,L,L,L).transpose(0,2,1,3).reshape(L*L,L*L)
        assert hs(gram-gram.T)<2.e-8
        self.fac=cho_factor(gram)
        rng=np.random.default_rng(101*l)
        X=rng.normal(size=(L,L))+1j*rng.normal(size=(L,L))
        assert hs(self.project(self.insert(X))-self.insert(X))<1.e-8*hs(X)

    def insert(self,X):
        return self.S@np.kron(X,self.om)@self.S.T

    def project(self,Y):
        L,R=self.L,self.R
        A=self.S.T@Y@self.S
        V=np.einsum("iajb,ab->ij",A.reshape(L,R,L,R),self.om,optimize=True)
        return self.insert(cho_solve(self.fac,V.ravel()).reshape(L,L))

def logmat(A):
    a,V=eigh(A,check_finite=False,driver="evd")
    assert a[0]>-1.e-10 and abs(a.sum()-1)<1.e-8
    return (V*np.log(np.maximum(1.e-16,a)))@V.conj().T,a[0]

def pairing(A,B):
    return np.einsum("ij,ji->",A,B).real

def directed(e,V,z,eta):
    vals=np.linspace(0,1,32769)
    bump=np.zeros_like(vals)
    bump[:-1]=np.exp(-1/(1-vals[:-1]**2))
    cum=cumulative_simpson(bump,x=vals,initial=0.)
    cum/=2*cum[-1]
    freq=(e[:,None]-e[None,:])/eta
    cut=.5-np.sign(freq)*np.interp(abs(freq),vals,cum)
    A=V@((V.T@(z[:,None]*V))*cut)@V.T
    assert hs(A+A.T-np.diag(z))<1.e-8
    return A.T@A

class Study:
    def __init__(self,n,h,beta,order=8,segs=1):
        self.n,self.a,self.h,self.beta=n,3,h,beta
        self.b,self.c=4,5
        self.H=chain(n,h)[0]
        self.sparse=csr_matrix(self.H)
        self.rho,self.prop=rotate_factory(self.H,beta)
        self.cuts={}
        for j in (self.a,self.b):
            self.cuts[j]=Cut(n,j,h,beta,self.rho,order,segs)
        self.gam={}
        for j in range(self.a,self.c+1):
            G=marginal(self.rho,1<<j)
            self.gam[j]=logmat(G)
            assert self.gam[j][1]>1.e-15
        H,z=chain(n-self.c,h)
        g,om,e,Q=gibbs(H,beta)
        self.mag=z.sum(axis=1)
        self.d1=directed(e,Q,self.mag,1.)
        self.dsmall=directed(e,Q,self.mag,.1)
        self.old=logmat(g)[0]
        self.el,self.Q=eigh(chain(self.a,h)[0])
        self.gh=chain(self.a,h)[1][:,0]

    def initial(self,kind):
        Q=self.Q
        if kind=="top":
            A=np.outer(Q[:,-1],Q[:,-1])
        elif kind=="raise":
            A=np.outer(Q[:,-1],Q[:,0])
        elif kind=="probe":
            A=self.gh[:,None]*self.cuts[self.a].xi
        elif kind=="warm":
            A=gibbs(chain(self.a,self.h)[0],.6*self.beta)[1]
        elif kind=="mixed":
            v=Q[:,-1]+1j*Q[:,-2]
            A=.45*self.cuts[self.a].xi+np.outer(v,v.conj())*.5
        elif kind=="match":
            A=self.cuts[self.a].xi
        else:raise KeyError(kind)
        X=self.cuts[self.a].insert(A)
        return X/hs(X)

    def observe(self,Y,adj=False):
        if adj:Y=Y.conj().T
        mass=hs(Y)**2
        assert mass>1.e-24
        # The selected row index evolves by conjugation. The other index
        # drops from the instantaneous formula for the normalized density.
        X=(Y@Y.conj().T)/mass
        D=1j*(self.sparse@X)
        D+=D.conj().T.copy()
        R=marginal(X,1<<self.a)
        dr=marginal(D,1<<self.a)
        data=[mass]
        for j in range(self.a,self.c+1):
            if j>self.a:
                R=marginal(R,2)
                dr=marginal(dr,2)
            lr,mn=logmat(R)
            gap=lr-self.gam[j][0]
            S=pairing(R,gap)
            J=pairing(dr,gap)
            assert S>-2.e-7
            if j>self.a:assert S<data[-3]+3.e-7,(j,S,data)
            data.extend([S,J,mn])
        M=R.diagonal().real@self.mag**2
        data.extend([pairing(R,lr-self.old),M,pairing(R,self.d1),pairing(R,self.dsmall)])
        return np.array(data)

    def rotate(self,Y,t):
        P=self.prop(t)
        return P@Y@P.conj().T

    def sample(self,kind,t,orient=0):
        Y=self.initial(kind)
        F=self.rotate(Y,t*.5)
        P=self.cuts[self.b].project(F)
        Q=F-P
        pf=hs(P)**2
        assert abs(hs(Q)**2+pf-1)<3.e-8
        assert abs(np.vdot(P,Q))<3.e-8
        events={"start":Y,"middle":F,"keep":P,"reject":Q}
        for key,X in (("free",F),("kept",P),("rejected",Q)):
            if hs(X)>1.e-11:events[key]=self.rotate(X,t*.5)
        if "rejected" in events:
            assert hs(events["kept"]+events["rejected"]-events["free"])<1.e-8
        for label,Y in events.items():
            if hs(Y)<1.e-11:continue
            for side in range(1+orient):
                vals=self.observe(Y,side)
                yield [self.n,self.h,self.beta,kind,t,side,label,self.cuts[self.a].steps,self.cuts[self.b].steps,
                       self.cuts[self.a].err,self.cuts[self.b].err,*vals]

COL="n h beta kind t adj slot sa sb erra errb mass Da Ja mina Db Jb minb Dc Jc minc isolated M2 D1 D01".split()
GROUPS=list(itertools.product((.25,.55,.8,1.),(.31,.56,.8,1.1,1.35)))
GRID=[(n,h,b) for n in range(7,12) for h,b in GROUPS]
KINDS=["top","raise","probe","warm","mixed"]
def trial(n,h,beta,folder,times,kinds,order=8,segs=1):
    tic=time.monotonic()
    print("initializing",n,h,beta,flush=True)
    S=Study(n,h,beta,order,segs)
    print("built",time.monotonic()-tic,[(k,x.steps,x.err) for k,x in S.cuts.items()],flush=True)
    match=S.initial("match")
    m=S.observe(match)
    assert max(abs(m[[1,2,4,5,7,8]]))<1.e-6,m
    assert hs(S.cuts[4].project(match)-match)<1.e-6
    rows=[]
    for num,t in enumerate(times):
        for k in kinds:
            for row in S.sample(k,t,int(k in ("raise","probe"))):
                assert len(row)==len(COL)
                rows.append(row)
        print("clock",num,"elapsed",round(time.monotonic()-tic,2),"rows",len(rows),flush=True)
    if folder:
        path=Path(folder)/("n%d_h%03d_b%03d.csv"%(n,round(100*h),round(100*beta)))
        with path.open("x",encoding="utf8",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(COL)
            w.writerows(rows)
    S.prop.cache_clear()
    chain.cache_clear()
    return rows

def times(n):
    return tuple((n-5)*s for s in (.04,.1,.2,.4,.75,1.,1.75,2.5))
if __name__=="__main__":
    if len(sys.argv)==1:
        trial(7,.8,.8,None,(.2,),["top","raise"])
    elif sys.argv[1]=="probe":
        n=int(sys.argv[2])
        trial(n,1.,1.35,None,(.25,),["raise"])
    else:
        start,end=map(int,sys.argv[2:4])
        for par in GRID[start:end]:
            trial(*par,sys.argv[1],times(par[0]),KINDS)
