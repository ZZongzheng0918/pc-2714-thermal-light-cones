"""Diagnostics for Sections 9 and 10. The thresholds here do not estimate a physical velocity."""
import math
import numpy as np
from scipy.linalg import svdvals

def signs(n):
    p=q=np.ones(1)
    while len(p)<n:
        p,q=np.r_[p,q],np.r_[p,-q]
        assert np.max(abs(abs(np.fft.fft(p))**2+abs(np.fft.fft(q))**2-2*len(p)))<1e-8
    return p

def shells():
    a=2.15
    eps=signs(4096)
    print("alpha=2.15  L   RS-grid   RS-compression   positive   (scale by L^(alpha-1/2))")
    for j in range(11):
        L=2**j
        d=np.arange(L,2*L)
        c=eps[d]*(L/d)**a/np.sqrt(L)
        # Pad the Laurent polynomial on a periodic chain of length 16 L.
        # Our finite matrix is an exact submatrix of this circulant.
        grid=np.max(np.abs(np.fft.fft(c,16*L)))
        assert grid<7
        if L<=64:
            k=np.arange(4*L)
            n=k[None,:]-k[:,None]
            mask=(n>=L)&(n<2*L)
            signed=np.zeros_like(n,dtype=float)
            signed[mask]=c[n[mask]-L]
            compression=svdvals(signed)[0]
            positive=svdvals(abs(signed))[0]
            assert compression<=grid+1e-12
            assert positive>=2**(-a-1)*np.sqrt(L)
            assert abs(positive-compression)>1e-7 or L<=2
            print(f"{L:4}  {grid:10.6f}    {compression:10.6f}    {positive:10.6f}")
        else:
            print(f"{L:4}  {grid:10.6f}     (grid only)")
    print("PASS shell compression and coherent comparison")

def budgets():
    # Logarithmic variables let us test extremely large r without rounding D to infinity.
    cases=0
    for a in (2.01,2.1,2.25,2.49,2.5):
        s=a-1.5
        for ell in (max(4.,2/(a-2)),500.,2000.,10000.):
            delta=1/ell
            u=1+delta
            theta=eta=delta/16
            w=2**((1+delta/2)/u)
            assert 2*(1-theta)**(-u)+2*eta<=w**u
            assert 2-w>=.4*delta
            logL=np.ceil(2*ell/np.log(2))*np.log(2)
            logC=2*(1-s)*ell+2*np.log(ell)
            for x in np.unique(np.r_[np.linspace(0,logL,401), logL+np.linspace(0,10000,401)]):
                # x = log(m), logL = log(L_*), ell = log D.
                small=np.logaddexp(-s*x,ell+(1-a)*logL)
                large=ell+(1-a)*x+2*np.log(np.logaddexp(np.log(2),x))
                # Explicit loose bound for log^2 growth beyond the crossover.
                assert min(small,large)+u*x-logC <= np.log(2000/(a-2)**2)
                cases+=1
    print(f"PASS {cases} distance-envelope tests across both regimes")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    shells()
    budgets()
