"""Check the homogeneous entropy-current obstruction. Scaled traces avoid underflow."""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import argparse, csv
from pathlib import Path
import numpy as np
from math import comb,cos,exp,sin,sqrt
root=Path(__file__).resolve().parents[1]
def phi(x):
    return np.sum(x*np.log(x),axis=-1)
def formulas(L,beta,g,theta,eps):
    k=np.arange(L+1,dtype=float)
    m=2*k-L
    w=np.array([comb(L,i)/(2**L) for i in range(L+1)])
    x=beta*g*m/L**1.5
    y=theta*m/sqrt(L)
    S=w@np.sin(y)**2
    assert abs(S-(1-cos(2*theta/sqrt(L))**L)/2)<1e-10
    mu=w@np.cosh(x)
    zbar=w@np.cosh(x/L)**L
    u=np.hypot(np.sinh(x),eps*np.sin(y))
    c=np.cosh(x)
    pert=np.column_stack((c+u,c-u))
    base=np.column_stack((np.exp(x),np.exp(-x)))
    total=w@(phi(pert)-phi(base))
    d=eps*S
    receiver=(mu+d)*np.log1p(d/mu)+(mu-d)*np.log1p(-d/mu)
    C=exp(beta*g)
    lower=S/(4*C*C)
    assert eps<=1/(2*C) and total>0.
    assert eps*eps*S/(2*C)<=total<=2*C*eps*eps*S
    assert lower<=receiver/total<=1+1e-10
    return S,zbar,total,receiver,lower
def direct(L,beta,g,theta,eps):
    # Trace out the idle middle. Work on the two complete edge blocks.
    d=2**L
    mag=np.array([L-2*i.bit_count() for i in range(d)])
    H=g*mag[:,None]*mag[None,:]/L**2.5
    diag=np.exp(-beta*H.ravel())
    Z=diag.sum()
    gamma=diag/Z
    rho=np.diag(gamma).astype(complex)
    rows=np.arange(d)*d
    rho[rows,rows+d-1]=1j*eps*np.sin(theta*mag/sqrt(L))/Z
    rho[rows+d-1,rows]=rho[rows,rows+d-1].conj()
    trleft=lambda a:np.trace(a.reshape(d,d,d,d),axis1=0,axis2=2)
    trright=lambda a:np.trace(a.reshape(d,d,d,d),axis1=1,axis2=3)
    suffix=np.diag(gamma.reshape(d,d).sum(axis=0))
    assert np.linalg.norm(trleft(rho)-suffix)<1e-12
    assert np.linalg.norm(trright(rho)-suffix)<1e-12
    relative=rho/np.sqrt(gamma[:,None]*gamma[None,:])
    lam=np.linalg.eigvalsh(relative)
    assert lam.min()>.49 and lam.max()<1.51
    time=theta*L/(2*g)
    u=np.exp(1j*time*H.ravel())
    after=u[:,None]*rho*u[None,:].conj()
    S,zbar,total,receiver,_=formulas(L,beta,g,theta,eps)
    exact=np.linalg.eigvalsh(rho)
    final=trleft(after)
    # The diagonal is invariant. Relative entropy is the entropy difference.
    assert np.linalg.norm(np.diag(final)-np.diag(suffix))<1e-12
    scale=d*zbar
    e1=abs((phi(exact)-phi(gamma))*scale-total)
    e2=abs((phi(np.linalg.eigvalsh(final))-phi(np.diag(suffix)))*scale-receiver)
    e3=abs(final[0,-1]*scale+eps*S)
    assert max(e1,e2,e3)<1e-10
    return max(e1,e2,e3)
def series():
    g=3**(-2.5)
    for L in [1,2,3,4,8,16,32,64,128,256,512,1024,2048]:
        for beta in (.4,2.0):
            for theta in (.125,.5):
                for eps in (.025,.2):
                    S,zbar,total,receiver,lower=formulas(L,beta,g,theta,eps)
                    small=L<=4
                    err=direct(L,beta,g,theta,eps) if small else -1
                    yield L,beta,theta,eps,S,zbar,total,receiver,receiver/total,lower,int(small),err
if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    values=np.array(list(series()))
    filename=root/"records"/"drop.csv"
    fields="L,beta,theta,epsilon,S,zbar,scaled_total,scaled_receiver,ratio,lower,direct,max_error"
    if args.save:
        filename.parent.mkdir(exist_ok=True,parents=True)
        with filename.open("w",encoding="ascii",newline="") as stream:
            w=csv.writer(stream,lineterminator="\n")
            w.writerow(fields.split(","))
            w.writerows([[format(v,".14g") for v in row] for row in values])
    assert filename.read_text().splitlines()[0]==fields
    np.testing.assert_allclose(values,np.loadtxt(filename,delimiter=",",skiprows=1),atol=1e-10,rtol=1e-7)
    print("Entropy drops",len(values),"rows",int(values[:,-2].sum()),"direct",
          values[:,-1].max(),"max error; ratio range",values[:,8].min(),values[:,8].max())
