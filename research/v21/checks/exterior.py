"""Verify joint energy truncation, range costs and two-point tests.
All finite matrices are constructed in coordinates, with a physical suffix
swap at the intervening reset. The finite parameter values do not certify an
asymptotic estimate.
"""
import importlib.util
from pathlib import Path
spec=importlib.util.spec_from_file_location("sp",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)
import numpy as np
from scipy.linalg import expm,eigh,svdvals
from itertools import product
import csv,sys
def eye(k):return np.eye(1<<k)
def K(*terms):
    v=np.array([[1.]])
    for a in terms:v=np.kron(v,a)
    return v
def Z(n,i):
    return np.diag(1.-2.*((np.arange(1<<n)>>(n-1-i))%2))
def state(n,h,beta):
    w,v=eigh(sp.ising(n,h))
    z=np.exp(-beta*(w-w[0]))
    return (v*(z/z.sum()))@v.T
def top(x):return np.linalg.eigvalsh((x+x.conj().T)*.5)[-1]
def op(x):return svdvals(x)[0]
def band(A,H0,H1,j):
    e,V=eigh(H0)
    f,W=eigh(H1)
    # Offset the bin boundaries away from exact symmetries.
    cuts=lambda s:np.floor(s+.271828)
    m=np.abs(cuts(f[:,None])-cuts(e[None,:]))<=j
    return W@(m*(W.T@A@V))@V.T
def trlast(X,r):
    l=len(X)//r
    return np.einsum("ambm->ab",X.reshape(l,r,l,r))
def evalcase(h,beta,t,j,rst,sign):
    # Layout L(2), buffer(1), test I(2), spare(2). Reset I only.
    n=5
    l=2
    spare=2
    hL=sp.ising(2,h)
    hM=sp.ising(1,h)
    hI=sp.ising(2,h)
    e,U=eigh(hL)
    v=U[:, -1:]
    ev=e[-1]
    per=state(2,h,beta)
    g=state(3,h,beta)
    H0=K(hL,eye(5))+K(eye(2),sp.ising(3,h),eye(2))+K(eye(5),hI)
    H1=K(hL,eye(5))+K(eye(2),hM,eye(4))+K(eye(3),hI,eye(2))+K(eye(5),hI)
    actual=sp.ising(5,h)
    cut=actual.copy()
    for i in range(2):
        for k in range(2,5):cut-=.65*(k-i)**(-2.5)*(Z(5,i)@Z(5,k))
    sw=eye(7).reshape(8,4,4,128).transpose(0,2,1,3).reshape(128,128)
    assert np.allclose(sw@sw,eye(7))
    A=K(expm(sign*1j*t*cut),eye(spare))@(sw if rst else eye(7))@Z(7,2)@K(expm(1j*t*actual),eye(spare))
    Aj=band(A,H0,H1,j)
    rem=op(A-Aj)
    # The bound holds for all small tilts. Test it with an independent norm.
    th=.12
    tilted=max(op(expm(s*th*H1)@A@expm(-s*th*H0)) for s in [-1,1])
    assert rem<=2*tilted*np.exp(-th*j)/(1-np.exp(-th))+1.e-10
    cap=(2*j+1)*np.exp(.5*beta*(j+1))
    if beta<=1.:
        assert op(expm(.5*beta*H1)@Aj@expm(-.5*beta*H0))<=cap+1.e-9
    # Exterior choices act on LM only, leaving the spare register untouched.
    he=K(hL,eye(1))+K(eye(2),hM)
    blocks=[]
    for r in (K(expm(1j*t*hL),eye(1)), expm(1j*t*sp.ising(3,h))):
        blocks.append(band(r,he,he,j)@K(v,eye(1)))
    mat=np.hstack(blocks)
    S,val,_=np.linalg.svd(mat,full_matrices=False)
    S=S[:,val>1.e-10]
    P=S@S.conj().T
    assert np.linalg.norm((eye(3)-P)@mat)<1.e-8
    gamma=K(expm(beta*(ev*np.eye(4)-hL)),state(1,h,beta))
    trcost=np.trace(P@gamma).real
    assert trcost<=2*np.exp(beta*(j+1))+1.e-8
    Ei=np.diag([1.,0.,0.,1.])
    m=Z(2,0)+Z(2,1)
    G=K(P,Ei,eye(2))
    rho=K(v@v.T,g,per)
    out=A@rho@A.conj().T
    out_j=Aj@rho@Aj.conj().T
    target=np.trace(G@out).real
    truncated=np.trace(G@out_j).real
    peq=np.trace(Ei@per).real
    assert truncated<=cap**2*peq*trcost+1.e-8
    assert np.sqrt(max(0.,target))<=np.sqrt(max(0.,truncated))+rem+1.e-9
    D=K(eye(3),Ei,eye(2))
    exterior=trlast(D@out_j@D,16)
    assert top(exterior-cap**2*peq*gamma)<=1.e-7
    p=np.trace(D@out).real
    pair=np.trace(K(P,m@m,eye(2))@out).real
    assert abs(pair-4*target)<1.e-9
    assert abs(np.trace(out)-1)<1.e-10
    return [h,beta,t,j,rst,sign,tilted,rem,S.shape[1],trcost,p,target,truncated,pair]
COL="h,beta,t,j,reset,sign,tilted,tail,rank,cost,prob,joint,after_band,pair".split(",")
def main():
    args=list(product((.25,.63,1.),(.4,.9,2.),(.25,1.,2.),(0,1,3),(0,1),(-1,1)))
    if len(sys.argv)==1:
        for i in (0,7,49,121,230,323):evalcase(*args[i])
        print("Six finite swaps, energy bands and joint tests checked")
        return
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(COL)
        for i,a in enumerate(args,1):
            w.writerow(evalcase(*a))
            if i%36==0:f.flush();print(i,flush=True)
if __name__=="__main__":main()
