"""Exact binomial affinity, with an independent two-level check for small cells.

The calculation uses the hard saturation alternative, covered by Proposition 15
asymptotically. It does not approximate a time-dependent local observable.
"""
import math
import numpy as np
from scipy.special import gammaln, logsumexp

def affinity(L, a=2.25, beta=1., kappa=1.5):
    k=np.arange(L+1)
    logw=gammaln(L+1)-gammaln(k+1)-gammaln(L-k+1)-L*math.log(2)
    logw-=logsumexp(logw)
    S=(L-2*k)*2**(-a)
    B=kappa*math.sqrt(L)*2**(-a)
    g=beta*L**(-a)
    u,v=g*S,g*np.clip(S,-B,B)
    # Twice the squared sinh is cosh(s)-1. Avoid cancellation at large L.
    def logmean(x):
        return np.log1p(np.exp(logw)@(2*np.sinh(x/2)**2))
    logA=logmean((u+v)/2)-(logmean(u)+logmean(v))/2
    assert logA<0
    if L<=16:
        p=np.array([L-2*i.bit_count() for i in range(1<<L)])*2**(-a)
        q=np.clip(p,-B,B)
        def psi(x):
            t=np.exp(-g*np.r_[x,-x]/2)
            return t/np.linalg.norm(t)
        assert abs(psi(p)@psi(q)-np.exp(logA))<1e-12
    # Number of independent units is ceil(exp(sqrt(L))).
    logn=np.sqrt(L)
    if logn<40:logn=np.log(np.ceil(np.exp(logn)))
    logloss=(logn+np.log(-logA))/np.log(10)
    return logA,logloss

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    print("L     -log(single affinity)    log10(-log(total affinity))")
    vals=[]
    for L in [4,8,16,64,256,1024,4096,16384,65536]:
        logA,logloss=affinity(L)
        print(f"{L:5d} {(-logA):21.8e} {logloss:19.6f}")
        vals.append(logloss)
    assert vals[-1]>50
    print("PASS independent binomial and small-system affinity checks")
