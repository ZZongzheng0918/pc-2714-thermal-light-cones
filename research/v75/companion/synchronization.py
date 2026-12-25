"""Independent stress test of synchronization from a real band-limited orbit.
Requires NumPy. Run after extracting the companion archive.
"""
from pathlib import Path
import csv
import numpy as np
import sys

def run():
    header="trial q cells band peak_count count_fraction max_ratio min_average_times_q integral_error mass_error reverse_error direct_error".split()
    yield header
    for a in range(100):
        q=8+4*a
        j=np.arange(q)
        m=q//2+1
        theta=2*np.pi*j/q
        # 32 full-grid samples per Fourier site over four cycles, plus endpoints.
        n=128*q
        mx=0
        mean=np.zeros(m)
        masserr=reverr=0.
        def weights(t):
            y=8*t[:,None]-theta
            # sin(qx/2)^2 / (q^2 sin(x/2)^2), folded to [-pi,pi].
            y=(y+np.pi)%(2*np.pi)-np.pi
            p=(np.sinc(q*y/(2*np.pi))/np.sinc(y/(2*np.pi)))**2
            b=p[:,:m].copy()
            b[:,1:-1]+=p[:,q-1:q//2:-1]
            return b
        for i in range(0,n,192):
            t=(np.arange(i,min(n,i+192))+.5)*np.pi/n
            B=weights(t)
            C=B*np.sin(t)[:,None]
            mean+=((1-t/np.pi)@C)/n
            mx=max(mx,int(np.max((C>=.05/q).sum(axis=1))))
            masserr=max(masserr, np.max(abs(B.sum(axis=1)-1)))
            if i==0:
                reverr=np.max(abs(weights(-t)-B))
        # The triangular average of sin(t) cos(8*r*t) is 1/[pi*(1-64*r^2)].
        r=np.arange(1,q)
        A=(1+2*np.cos(theta[:m,None]*r)@((1-r/q)/(1-64*r*r)))/(q*np.pi)
        A[1:-1]*=2
        # Direct Fourier vectors and the imaginary two-level observable.
        t=.271+.007*a
        c=np.array([1.,np.exp(1j*t)])/np.sqrt(2.)
        J=np.array([[0,-1j],[1j,0]])
        val=(c.conj()@J@c).real
        d=np.exp(8j*t*j)/np.sqrt(q)
        p=abs(np.fft.fft(d,norm='ortho'))**2
        direct=p[:m].copy()
        direct[1:-1]+=p[q-1:q//2:-1]
        derr=max(abs(val*direct-np.sin(t)*weights(np.array([t]))[0]))
        err=np.max(abs(A-mean))
        assert err<1.e-6 and masserr<1.e-9 and reverr<1.e-9 and derr<1.e-9
        assert np.min(A)*q>.30 and abs(A.sum()-1/np.pi)<1.e-10
        assert mx<=2*np.sqrt(10*q)+2
        yield a+1,q,m,8*(q-1)+1,mx,mx/m,mx/np.sqrt(q),min(A)*q,err,masserr,reverr,derr

if __name__=="__main__":
    if not __debug__: raise SystemExit("Assertions required")
    rows=list(run())
    target=Path(__file__).with_name("synchronization.csv")
    if "--record" in sys.argv:
        with target.open("w",encoding="utf8",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows(rows)
    np.testing.assert_allclose(np.array(rows[1:]),np.loadtxt(target,skiprows=1,delimiter=","),rtol=1.e-7,atol=1.e-9)
    print("Checked",len(rows)-1,"cases. Last row",rows[-1])
    print("Worst numerical integration error",max(w[8] for w in rows[1:]))
