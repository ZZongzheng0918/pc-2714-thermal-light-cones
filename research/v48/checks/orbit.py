"""Orbits and effects for short physical chains."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse
from gibbs import setup

def opsum(P,coef):
    return sum(v*a for v,a in zip(coef,P))

def real_case(n,h,beta):
    initial,w,tau,P,frame,ops=setup(n,h,beta)
    H=h*sum(z[0] for z in ops)+sum(ops[i][2]@ops[j][2]/(j-i)**2.5
        for i in range(n) for j in range(i+1,n))
    energies,Q=np.linalg.eigh(H)
    E=(energies[:,None]-energies[None,:]).ravel()
    B=np.kron(Q,Q.conj())
    def U(t): return (B*np.exp(1j*t*E))@dag(B)
    I=np.eye(4**n)
    Ps=[I*0]+[frame(k)@dag(frame(k)) for k in range(1,n)]+[I]
    D=[b-a for a,b in zip(Ps,Ps[1:])]
    A=sum(I-p for p in Ps[1:-1])
    assert norm(A-opsum(D,np.arange(n)))<1e-10
    X=tau(.43,initial).ravel()
    sets=[]
    for nu in [0.,.83,-1.1]:
        rows=[]
        for j in range(1,n):
            z=np.diag(ops[j-1][2]).real
            f=.5*(z[:,None]-z)+.5*np.tanh(beta*nu/4)*(z[:,None]+z)
            f=(f*(abs(f)>.11)).ravel()
            R=U(.24*nu)
            Fi=(f[:,None]*(dag(R)@((I-Ps[j-1])@Ps[j])))
            # Store the effect. The outer unitary cancels.
            rows.append(dag(Fi)@Fi)
        sets.append(sum(rows))
    return U,X,D,A,sets
