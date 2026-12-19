"""Rational upper bound on the infrared integral and spectral-edge checks."""
from fractions import Fraction as F
from math import factorial,isqrt
import sys,importlib.util,csv,itertools
from pathlib import Path
def invroot(x):
    # Reciprocal square root rounded upwards.
    u=10**10
    return F(isqrt(u*u*x.denominator//x.numerator)+1,u)
def cos_upper(x):
    # Taylor remainder at x/64, Lipschitz error of cos(2t)=2 cos(t)^2-1.
    # Round every step to a rational grid of mesh 10^-24, clipping to [-1,1].
    assert 0<=x<128
    v=x/64
    q=sum((-1)**j*v**(2*j)/factorial(2*j) for j in range(13))
    err=F(2**26,factorial(26))
    U=10**24
    for _ in range(6):
        q=min(F(1),max(F(-1),q))
        q=F(q*U//1,U)
        err+=F(1,U)
        q=2*q*q-1
        err*=4
    return min(F(1),q+err)
def certificate():
    assert F(633,1000)**2>F(2,5)
    pi_lower=F(314,100)
    head=4*F(633,1000)/(2*pi_lower)*(invroot(F(313,100))+invroot(F(25,10)))
    tail=F()
    for i in range(150):
        x=F(4,25)+F(i,50)
        lower=F()
        for r in range(1,33):
            c=cos_upper(x*r)
            upper_sqrt=F(isqrt(r*10**24)+1,10**12)
            lower+=2*(1-c)/(r*r*upper_sqrt)
        assert lower>0
        tail+=invroot(lower)/(50*pi_lower)
    assert head<F(49,100) and tail<F(70,100)
    assert (head+tail)<F(119,100)
    print("Rational certificate",float(head),float(tail),float(head+tail))
    # Crude transverse bound and remaining zero mode.
    assert 2/pi_lower+F(1,100)+F(2,10000)<F(65,100)
    assert F(119,100)**2*F(65,100)<F(99,100)**1*F(97,100)**2
def scans(sizes,hs,etas):
    spec=importlib.util.spec_from_file_location("filters",Path(__file__).with_name("frequency.py"))
    f=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    import numpy as np
    from scipy.linalg import eigh
    from scipy.special import zeta
    for d,h in itertools.product(sizes,hs):
        H=f.sp.ising(d,h)
        ev,V=eigh(H,driver="evd")
        m=np.array([d-2*i.bit_count() for i in range(1<<d)])
        z=V[:,-1]
        raw=V.T@(m*z)
        gap=ev[-1]-ev
        xsum=(ev[-1]-np.dot(z*z,H.diagonal()))/h
        assert abs(np.sum(gap*raw**2)-2*h*xsum)<2.e-8
        # Directly apply the real-space transverse force to the top eigenstate.
        ar=np.arange(len(H))
        signs=1.-2.*((ar[:,None]>>np.arange(d))%2)
        force=np.zeros_like(z)
        field=np.zeros_like(z)
        for k in range(d):
            c=np.zeros(d)
            for j in range(d):
                if j!=k:c[j]=abs(j-k)**(-2.5)
            B=signs@c
            field+=B
            force+=B*(z-z[ar^(1<<k)])
        K=2*zeta(2.5,1.)
        bd=V.T@((K*m-field)*z)
        direct=V.T@force
        assert np.max(abs((gap**2+4*h*(K-h))*raw-4*h*(direct+bd)))<1.e-7
        m2=raw@raw
        for eta in etas:
            filt=f.cut(2*gap/eta-3)
            mz=np.linalg.norm(raw*filt)**2
            zz=np.linalg.norm(filt*direct/(K-h))**2
            assert (m2-mz)*eta<=2*h*xsum+1.e-8
            assert mz<=m2+1.e-8 and m2<=d*d+1.e-8
            yield [d,h,eta,gap[-2],xsum/d,m2/d**2,mz/d**2,zz/d**2]
COL="d h eta gap xmean m2 near force".split()
if __name__=="__main__":
    certificate()
    if len(sys.argv)==1:
        print("Spectral-edge checks",len(list(scans((5,6),(.25,.63,1.),(.05,.4)))))
    else:
        with Path(sys.argv[1]).open("x",encoding="utf8",newline="") as out:
            w=csv.writer(out,lineterminator="\n")
            w.writerow(COL)
            w.writerows(scans(range(4,12),(.25,.63,1.),(.01,.05,.1,.4)))
