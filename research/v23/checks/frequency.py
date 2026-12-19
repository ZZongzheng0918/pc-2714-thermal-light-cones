"""Energy lowering, the elastic channel and the exact transverse force."""
import importlib.util,sys,csv,time
from pathlib import Path
spc=importlib.util.spec_from_file_location("sp",Path(__file__).with_name("spectrum.py"))
sp=importlib.util.module_from_spec(spc)
spc.loader.exec_module(sp)
import numpy as np
from scipy.linalg import eigh,eigvalsh
from scipy.special import zeta
from scipy.integrate import cumulative_simpson

def density(x):
    y=np.zeros_like(x)
    inside=abs(x)<1
    y[inside]=np.exp(-1/(1-x[inside]**2))
    return y
fs=np.linspace(0,1,65537)
ft=cumulative_simpson(density(fs),x=fs,initial=0.)
ft=ft/(2*ft[-1])
def cut(x):
    return .5-np.sign(x)*np.interp(abs(x),fs,ft)
def op(X):
    a=eigvalsh(X,check_finite=False)
    return max(-a[0],a[-1])
def sweep(d,h,widths):
    # H is the isolated terminal interval. Use the full energy basis.
    H=sp.ising(d,h)
    e,V=eigh(H,driver="evd",check_finite=False)
    bits=np.arange(2**d)
    Z=1.-2.*((bits[:,None]>>np.arange(d))%2)
    M=Z.sum(axis=1)
    m=V.T@(M[:,None]*V)
    w=e[:,None]-e[None,:]
    k=2*zeta(2.5,1.)
    s=np.zeros_like(H)
    fields=0.
    for i in range(d):
        b=Z@np.array([abs(i-j)**(-2.5) if i!=j else 0. for j in range(d)])
        fields+=b
        s[bits,bits]+=b
        s[bits,bits^(1<<i)]-=b
    boundary=k*M-fields
    assert np.max(abs(boundary))<=2*zeta(1.5,1.)+1.e-9
    s[bits,bits]+=boundary
    fm=V.T@s@V
    residual=np.max(abs((w*w+4*h*(k-h))*m-4*h*fm))
    assert residual<2.e-9
    R=.8*d
    # Apply the magnetic projection in physical coordinates.
    rows=V[abs(M)>=R]
    for eta in widths:
        f=cut(w/eta)
        chi=cut(2*abs(w/eta)-3)
        D=m*f
        soft=f*chi
        A=D*(1-chi)
        tight=D*chi
        assert np.max(abs(D+D.T-m))<1.e-12
        assert np.max(abs(A[w>=-eta]))<1.e-13
        B=D.T@D
        com=D@D.T-B
        cn=op(com)
        cm=np.max(abs(D@m-m@D-com))
        assert cm<1.e-9
        vu,Pu=eigh(B,driver="evd",check_finite=False)
        Q=Pu[:,vu<=R**2/16]
        overlap=np.linalg.svd(rows@Q,compute_uv=False)[0] if Q.shape[1] else 0.
        U=V.T@((M*M)[:,None]*V)-4*B
        assert eigvalsh(U,check_finite=False)[-1]<=2*cn+1.e-8
        # Resolvent identity on the soft channel with the boundary included.
        assert np.max(abs(tight-soft*fm/(k-h)+soft*(w*w)*m/(4*h*(k-h))))<1.e-10
        # The maximal-energy incoming vector permits a large resonant matrix element.
        top=np.linalg.norm(m[:,-1])
        low=np.linalg.norm(tight[:,-1])
        down=np.linalg.norm(A[:,-1])
        gap=e[-1]-e[-2]
        vel=np.linalg.norm(D[:,-1])
        assert np.linalg.norm(D[-1,:])**2<=vel**2+cn+1.e-8
        yield [d,h,eta,k,gap,residual,cm,cn,overlap,Q.shape[1],top,low,down,vel,
               np.linalg.norm(tight-soft*fm/(k-h),'fro')/np.sqrt(2.**d)]
COL="d,h,eta,K,gap,force_residual,comm_residual,comm_norm,overlap,rank,top,elastic,down,filtered,force_rms".split(",")
def main():
    if len(sys.argv)==1:
        rows=list(sweep(5,.63,(.1,.4)))
        print("Spectral identity, one-sided operator bound and transverse force",len(rows))
    else:
        with Path(sys.argv[1]).open('x',encoding='utf8',newline='') as f:
            wr=csv.writer(f,lineterminator='\n')
            wr.writerow(COL)
            stamp=time.monotonic()
            for d in range(4,12):
                for h in (.25,.63,1.):
                    wr.writerows(sweep(d,h,(d**(-.4),.1,.01)))
                    f.flush()
                    print(d,h,'elapsed %.1f'%(time.monotonic()-stamp),flush=True)
if __name__=="__main__":main()
