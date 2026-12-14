"""Finite diagnostics for the tunnelling proof. Python 3 with NumPy.
The tiny one-group example tests identities, not the large-k estimates.
"""
from itertools import permutations, product
from fractions import Fraction
from math import factorial, sqrt
import numpy as np
import mpmath as mp

def walls(z):
    return sum(i != j for i,j in zip(z,z[1:]))

def walk(n):
    # a=1/4 makes the reciprocal of the energy increment 2/walls.
    total=Fraction()
    for pi in permutations(range(n)):
        t=[0]*n
        wt=Fraction(1)
        z=[1]*n
        action=0
        for j,i in enumerate(pi):
            z[i]=-1
            t[i]=j*(j+1)//2
            if j<n-1:
                wt *= Fraction(2,walls(z))
                action += (j+1)*walls(z)
        assert action==sum(abs(i-j) for i,j in zip(t,t[1:]))
        total+=wt
    assert total==4**(n-1)
    print("m=%d, paths=%d, exact A=%d"%(n,factorial(n),total))

for n in range(2,9):
    walk(n)
print("PASS exact wall integrals and elapsed-time identities")

# Three senders. One active receiver, one shell of length L=1.
# The X field is chosen inside the interval for m=3.
a=0.25
m=3
A=a**(1-m)
kap=np.array([0.00066,-0.00020,-0.00046])
w=4.**(-2.5)
q=0.47
X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
I=np.eye(2)
J=np.eye(4)
kr=np.kron
send=list(product([1,-1],repeat=m))
def matrix(z,g):
    D=-a*sum(i*j for i,j in zip(z,z[1:]))
    return D*J+kr(g*X+np.dot(kap,z)*Z,I)+kr(I,q*X+w*z[-1]*Z)

def pair(z,g):
    z2=tuple(-i for i in z)
    E,v=np.linalg.eigh(matrix(z,g))
    _,u=np.linalg.eigh(matrix(z2,g))
    # Align the vectors with positive overlaps at the two endpoints.
    u*=np.where(np.sum(u*v,axis=0)<0,-1.,1.)
    amps=[]
    for j,e in enumerate(E):
        tot=0
        for pi in permutations(range(m)):
            y=list(z)
            f=v[:,j]
            for i in pi[:-1]:
                y[i]*=-1
                f=np.linalg.solve(e*J-matrix(y,g),f)
            tot+=u[:,j]@f
        amps.append(tot/A)
    return np.array(amps),v,u

polar=send[0]
mixed=(1,-1,1)
rows=[]
for g in [1e-4,1e-6,1e-8,1e-10]:
    cp=pair(polar,g)[0]
    cn=pair(mixed,g)[0]
    rows.append(np.max(abs(cn)))
    print("g=%8.1e   polar min/max=% .8f,% .8f   mixed max abs=%.6e"%(g,cp.min(),cp.max(),rows[-1]))
assert rows[-1]<1e-4*rows[0] and min(cp)>.9
print("PASS suppression of a mixed pair as the auxiliary field decreases")

def dense(g,h):
    H=np.zeros((32,32))
    for i,z in enumerate(send):
        H[4*i:4*i+4,4*i:4*i+4]=matrix(z,g)
        for j in range(m):
            zz=list(z)
            zz[j]*=-1
            k=send.index(tuple(zz))
            H[4*i:4*i+4,4*k:4*k+4]=h*J
    return H

def limit(g,u):
    W=np.zeros((32,32),complex)
    for i,z in enumerate(send[:4]):
        amp,left,right=pair(z,g)
        j=7-i
        for k,c in enumerate(amp):
            p=np.zeros(32)
            b=np.zeros(32)
            p[4*i:4*i+4]=left[:,k]
            b[4*j:4*j+4]=right[:,k]
            W+=np.cos(u*c)*(np.outer(p,p)+np.outer(b,b))
            W+=1j*np.sin(u*c)*(np.outer(p,b)+np.outer(b,p))
    return W

def project(W,rho,tail):
    n=32//tail
    def tr(O):
        return np.trace(O.reshape(n,tail,n,tail),axis1=1,axis2=3)
    return kr(tr(W@rho)@np.linalg.inv(tr(rho)),np.eye(tail))

g=0.0013
beta=0.41
u=.78
Zp=kr(np.diag([z[-1] for z in send]),J)
W0=limit(g,u)
assert np.linalg.norm(W0.conj().T@W0-np.eye(32)) < 1e-11
def exact(h):
    d,U=np.linalg.eigh(dense(g,h))
    v=np.exp(-beta*d)
    rho=Zp@((U*(v/v.sum()))@U.T)@Zp
    if not h:
        return W0,rho,d,U
    t=u/(2*A*h**m)
    e=(U*np.exp(1j*t*(d-d[0])))@U.T
    return e@Zp@e.conj().T@Zp,rho,d,U

def channel(W,rho):
    M=project(W,rho,2)
    # Swap R and the last sender so that the trace removes sender m and receiver.
    perm=np.arange(32).reshape(4,2,2,2).transpose(0,2,1,3).ravel()
    def swap(O):
        return O[np.ix_(perm,perm)]
    N=swap(project(swap(W),swap(rho),4))
    assert np.linalg.norm(N[:4,-4:])<1e-14
    D=M-N
    comm=Zp@D-D@Zp
    return (np.trace(rho@comm.conj().T@comm).real, np.linalg.norm(M[:4,-4:]))
tgt=channel(*exact(0)[:2])
amp,v,b=pair(polar,g)
print("h            splitting/A error    echo error    projected cost    channel norm")
records=[]
for h in [0.008,0.004,0.002,0.001,0.0005,0.00025,0.000125,0.0000625,0.00003125,1e-6]:
    W,rho,d,U=exact(h)
    if h<.00001:
        # Avoid subtracting almost equal doubles before long time evolution.
        # Diagonalize the same real symmetric matrix at 55 decimal digits.
        with mp.workdps(55):
            d0,V=mp.eigsy(mp.matrix(dense(g,h).tolist()))
            U=np.array(V.tolist(),float)
            d=list(d0)
            t=mp.mpf(u)/(2*A*mp.mpf(h)**m)
            e=(U*np.array([complex(mp.exp(mp.j*t*(x-d[0]))) for x in d]))@U.T
            W=e@Zp@e.conj().T@Zp
            ds=d
    err=[]
    for j in range(4):
        x=v[:,j]@U[:4,:]
        y=b[:,j]@U[-4:,:]
        i1=np.argmax(abs(x+y))
        i2=np.argmax(abs(x-y))
        if h<.00001:
            with mp.workdps(55):
                gap=float((mp.mpf(ds[i1])-mp.mpf(ds[i2]))/(2*A*mp.mpf(h)**m))
        else:
            gap=(d[i1]-d[i2])/(2*A*h**m)
        err.append(abs(gap-amp[j]))
    val=channel(W,rho)
    records.append((max(err),np.linalg.norm(W-W0,2),*val))
    print("%12.5g"%h," ".join("%15.8g"%x for x in records[-1]))
print("limiting projected cost and channel norm",*tgt)
assert records[-1][0]<1e-8 and records[-1][1]<.001
assert records[-1][1]<records[0][1]*.2
assert max(abs(x-y) for x,y in zip(records[-1][2:],tgt))<.001
assert tgt[0]>.3 and tgt[1]>.5
print("PASS direct splitting, tag echo and weighted prefix projection")
