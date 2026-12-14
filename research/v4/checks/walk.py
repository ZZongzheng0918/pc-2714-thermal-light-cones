"""An abstract obstruction, not a counterexample for spin systems. Section 16."""
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm

def rates(s,L):
    n=1<<L
    x=np.arange(n)
    omega=2*np.pi*np.fft.fftfreq(n)
    vals=np.zeros_like(omega)
    v=0.
    for l in range(1,L+1):
        vals+=-2*np.sin(l*omega)*l**(-1-s)
        v+=2*l**(-s)
    return n,x,vals,v

def moment(f):
    return max(norm(f),len(f)**.25*np.mean(abs(np.fft.fft(f))**(4/3))**.75)

def tiny(s):
    L=6
    n,x,phase,v=rates(s,L)
    S=np.roll(np.eye(n),1,axis=0)
    G=sum((np.linalg.matrix_power(S,l)-np.linalg.matrix_power(S.T,l))/l**(1+s)
          for l in range(1,L+1))
    t=n/(4*v)
    U=expm(t*G)
    F=np.fft.ifft(np.fft.fft(np.eye(n),axis=0)*np.exp(1j*t*phase)[:,None],axis=0)
    assert norm(F-U)<1.e-10
    radius=np.minimum(x,n-x)
    modes=np.clip(radius-n//8,0,n//8)
    # Check row and column support under the plateau reindexing.
    for a in range(n//8):
        for b in range(a+1,n//8+1):
            for l in range(1,n//2+1):
                m=(modes<=a)&(np.roll(modes,-l)>b)
                assert m.sum()<=2*l and (not m.any() or l>=b-a)
    return norm(U-F)

def run():
    print("s   L    N     velocity   time/d    packet_error    leakage    input_moment")
    for s in (.51,.75,1.):
        print(f"direct_matrix_vs_fft={tiny(s):.3g}")
        errors=[]
        for L in (10,12,14,16,18):
            n,x,phase,v=rates(s,L)
            u=32*(x/n-3/32)
            z=np.zeros(n)
            sel=abs(u)<1
            z[sel]=np.exp(-1/(1-u[sel]**2))
            z/=norm(z)
            t=n/(4*v)
            exact=np.fft.ifft(np.exp(1j*t*phase)*np.fft.fft(z))
            shifted=np.roll(z,n//4)
            delta=norm(exact-shifted)
            errors.append(delta)
            m=moment(z)
            outside=np.minimum(x,n-x)>n/4
            leakage=norm(exact[outside])
            assert abs(m-moment(exact))<2.e-10 and m<8
            assert np.all(z[x>n//8]==0) and np.all(shifted[~outside]==0)
            assert 1-leakage<=delta+1e-11 and abs(norm(exact)-1)<1e-10
            print(f'{s:.2f} {L:2d} {n:7d}   {v:8.4f} {t/(n/8):9.6f}  {delta:11.4g}  {leakage:.7f}  {m:9.5f}')
        assert all(b<a for a,b in zip(errors,errors[1:])) and errors[-1]<.001
    print('PASS 3 matrix exponential comparisons and 15 packet evolutions')
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    run()
