"""Inspect directed energy products on the same physical input at all times."""
from pathlib import Path
import importlib.util,csv,sys,time,itertools
def module(name):
    s=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+".py"))
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m
q=module("quench")
sp=q.sp
f=module("frequency")
import numpy as np
from scipy.linalg import eigh
from scipy.special import zeta
def norm2(X):return np.vdot(X,X).real
def trajectory(n,h,beta,times,meshes):
    l=n-6
    e,rot=q.sectors(n,h)
    W=sp.parts(6,h,beta)[0]
    B=sp.rows(e,12.,np.arange(0,1<<n,16))
    peak,v,parity,j,rank=q.bands(sp.effect(B,l,W),q.basis(l,h),.01)
    X=np.kron(v[:,None],W)
    d=4
    H=sp.ising(d,h)
    a,V=eigh(H)
    w=a[:,None]-a[None,:]
    m=np.array([4-2*i.bit_count() for i in range(16)])
    M=V.T@(m[:,None]*V)
    K=2*zeta(2.5,1.)
    z=np.array([[1-2*((i>>k)%2) for k in range(4)] for i in range(16)])
    S=np.zeros((16,16))
    for k in range(4):
        b=z@np.array([abs(k-r)**(-2.5) if k!=r else 0. for r in range(4)])
        S[np.arange(16),np.arange(16)]+=b
        S[np.arange(16),np.arange(16)^(1<<k)]-=b
    S=V.T@S@V
    for t in times:
        Y=rot(X,t).reshape(1<<(n-4),16,64).transpose(1,0,2).reshape(16,-1)
        p=norm2(Y[[0,-1]])
        m2=norm2(m[:,None]*Y)
        if t==12.:assert abs(p-peak)<1.e-8
        Y=V.T@Y
        # Store the observed reduced state in the terminal energy basis.
        rho=Y@Y.conj().T
        def weight(A):return np.trace(A@rho@A.conj().T).real
        assert abs(weight(M)-m2)<1.e-9
        for eta in meshes:
            phi=f.cut(w/eta)
            chi=f.cut(2*abs(w/eta)-3)
            minus=(1-chi)*phi*M
            plus=minus.T
            elastic=chi*M
            force=chi*S/(K-h)
            assert np.linalg.norm(M-minus-plus-elastic)<1.e-9
            diag=weight(minus)+weight(plus)+weight(elastic)
            assert abs(np.trace((minus@plus-plus@minus)@rho).real-weight(plus)+weight(minus))<1.e-9
            for sign,A in ((-1,minus),(1,plus)):
                C=A.T@A
                defect=f.op(A@A.T-C)
                x=np.eye(16)
                values=[weight(x)]
                for r in range(1,7):
                    x=x@A
                    assert np.max(abs(x[sign*w<r*eta-1.e-10]))<1.e-8
                    if r*eta>a[-1]-a[0]+1.e-9:assert np.linalg.norm(x)<1.e-9
                    val=weight(x)
                    if r>1:
                        assert values[-1]**2<=values[-2]*(val+defect*values[-1])+1.e-7
                    values.append(val)
                yield [n,h,beta,t,eta,sign,peak,parity,int(j),rank,p,m2,
                       weight(elastic),weight(force),weight(minus),weight(plus),m2-diag,defect,*values[1:]]
COL="n,h,beta,t,eta,sign,peak,parity,window,rank,prob,M2,elastic2,force2,down2,up2,interference,defect,p1,p2,p3,p4,p5,p6".split(",")
def main():
    if len(sys.argv)==1:
        print("Actual coupled ladder checks",len(list(trajectory(8,.63,.71,[0.,2.,12.],[.1,1.]))))
        return
    start=time.monotonic()
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
        c=csv.writer(out,lineterminator="\n")
        c.writerow(COL)
        for n,h,beta in itertools.product((8,9,10,11,12),(.25,.63,1.),(.71,2.,4.)):
            c.writerows(trajectory(n,h,beta,[0.,2.,8.,12.,24.],[.01,.1,.4,1.,2.]))
            out.flush()
            print(n,h,beta,'elapsed %.1f'%(time.monotonic()-start),flush=True)
if __name__=="__main__":main()
