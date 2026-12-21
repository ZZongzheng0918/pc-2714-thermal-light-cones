"""Gibbs transport and test models from research note 37."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from pathlib import Path
import argparse, csv
root=Path(__file__).resolve().parents[1]
from functools import reduce
from scipy.integrate import solve_ivp

norm = np.linalg.norm
dag = lambda a: a.conj().T
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]], complex)
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.]).astype(complex)
def tensor(seq):
    return reduce(np.kron, seq)
def gibbs(H,beta):
    vals,U = np.linalg.eigh(H)
    ex = np.exp(-beta*(vals-min(vals))*.5)
    return (U*ex).dot(dag(U))/norm(ex)
def unitary(H,t):
    vals,U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*vals)).dot(dag(U))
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

def action(H,t,V):
    U=unitary(H,t)
    return U@V@dag(U)
def chain(n,alpha,h):
    ops=[[tensor([P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
def cut_basis(bonds,fields,beta,k):
    n=len(fields)
    da,dr=2**k,2**(n-k)
    F=sum(fields)+sum(g for (i,j),g in bonds.items() if not i<k<=j)
    V=sum(g for (i,j),g in bonds.items() if i<k<=j)
    S=transport(F,V,beta)
    right=sum(fields[k:])+sum(g for (i,j),g in bonds.items() if i>=k)
    R=gibbs(right[:dr,:dr],beta)
    q=np.column_stack([(S@np.kron(a,R)@dag(S)).ravel() for a in np.eye(da**2).reshape(-1,da,da)])
    return np.linalg.qr(q)[0]




class Thermal:
    def __init__(self,H,beta):
        x,U=np.linalg.eigh(H)
        t=np.exp(-beta*(x-x.min()))
        self.g=t/t.sum()
        self.U=U
        self.w=self.ref(.5)
    def ref(self,r):
        return (self.U*self.g**r)@dag(self.U)

def selected(A,cut,pos):
    y=(cut@(dag(cut)@A.ravel())).reshape(A.shape)
    return y if pos else A-y

def cases():
    for n in (3,4):
        for h in (.54,.99):
            for beta in (.5,1.25):
                for mix in (0,1):
                    ops,bonds,fields=chain(n,2.5,h)
                    if mix:
                        bonds={(i,j):.71*w+.29*(-1)**i*ops[i][0]@ops[j][1]/(j-i)**2.5 for (i,j),w in bonds.items()}
                    H=sum(fields)+sum(bonds.values())
                    th=Thermal(H,beta)
                    cuts=[cut_basis(bonds,fields,beta,i) for i in range(1,n)]
                    assert max(norm(selected(th.w,c,False)) for c in cuts)<2e-10
                    yield (n,mix,h,beta),H,th,cuts,ops[0][mix]@th.w

def store(name,source,save):
    fields=next(source)
    values=np.array(list(source))
    assert np.isfinite(values).all()
    file=root/"records"/(name+".csv")
    if save:
        file.parent.mkdir(parents=True,exist_ok=True)
        with file.open("w",encoding="ascii",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(fields)
            w.writerows([[format(v,".13g") for v in row] for row in values])
    assert file.read_text().splitlines()[0]==",".join(fields)
    np.testing.assert_allclose(values,np.loadtxt(file,delimiter=",",skiprows=1),atol=1e-7,rtol=1e-6)
    print(name,len(values),"rows",flush=True)
    for field,col in zip(fields,values.T):
        print(field,"%.7g .. %.7g"%(col.min(),col.max()))
