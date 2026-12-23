"""Common routines for the consolidated paper."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from pathlib import Path
import argparse, csv
root=Path(__file__).resolve().parents[1]
from functools import reduce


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
def chain(n,alpha,h):
    ops=[[tensor([P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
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

def projection(n,J,fields,outer,beta,steps=20):
    # Group the arbitrary and the Gibbs sites; use physical ordering for the ODE.
    ext=list(outer)
    mid=sorted(set(range(n))-set(outer))
    perm=ext+mid
    H=sum(J.values())+sum(fields)
    K=sum(M for (i,j),M in J.items() if (i in mid)!=(j in mid))
    F=H-K
    def gen(t):
        e,u=np.linalg.eigh(F+t*K)
        r=beta*(e[:,None]-e)/4
        weight=np.divide(np.tanh(r),r,out=np.ones_like(r),where=abs(r)>1e-13)
        return (-beta/4)*u@(weight*(dag(u)@K@u))@dag(u)
    S=np.eye(2**n)
    dt=1./steps
    A=gen(0)
    for j in range(steps):
        B=gen((j+.5)*dt)
        C=gen((j+1)*dt)
        v1=A@S
        v2=B@(S+dt*v1/2)
        v3=B@(S+dt*v2/2)
        v4=C@(S+dt*v3)
        S=S+dt/6*(v1+2*v2+2*v3+v4)
        A=C
    full=S@gibbs(F,beta)@dag(S)
    error=norm(full/norm(full)-gibbs(H,beta))
    assert error<5e-8
    a=2**len(ext)
    b=2**len(mid)
    order=np.arange(2**n).reshape((2,)*n).transpose(perm).ravel()
    inv=np.argsort(order)
    R=sum([fields[i] for i in mid]+[M for (i,j),M in J.items() if i in mid and j in mid])
    root=gibbs(R[np.ix_(order[:b],order[:b])],beta)
    cols=[]
    for x in np.eye(a*a):
        M=np.kron(x.reshape(a,a),root)[np.ix_(inv,inv)]
        cols.append((S@M@dag(S)).ravel())
    return np.linalg.qr(np.stack(cols,axis=1),mode="reduced")[0],error




def mass(v):
    return np.vdot(v,v).real
def entropy(v,H,beta):
    p=mass(v)
    if p<1.e-26:
        return 0.
    rho=v@dag(v)/p
    r=dag(v)@v/p
    e=np.linalg.eigvalsh(H)
    lz=np.log(np.exp(-beta*e).sum())
    s=np.linalg.svd(v,compute_uv=False)**2/p
    s=s[s>0]
    return p*(2*(lz+s@np.log(s))+beta*np.trace((rho+r)@H).real)
def cut(v,P):
    a=(P@v.ravel()).reshape(v.shape)
    return a,v-a

def one_chain(n,h,beta):
    ops,J,F=chain(n,2.5,h)
    H=sum(J.values())+sum(F)
    O=gibbs(H,beta)
    P={0:np.zeros((4**n,4**n)),n:np.eye(4**n)}
    for i in range(1,n):
        Q,_=projection(n,J,F,range(i),beta)
        P[i]=Q@dag(Q)
        assert norm(P[i]@O.ravel()-O.ravel())<1e-7
    return H,O,P,ops
