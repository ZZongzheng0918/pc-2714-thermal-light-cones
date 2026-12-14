"""Test algebra in (14) on noncommuting four-spin systems with a clipped block.

The small clipping threshold deliberately activates clipping. Tests of identities
at small volume cannot decide the asymptotic conjecture.
"""
from pathlib import Path
import runpy
import numpy as np
from scipy.linalg import expm, eigh
lib=runpy.run_path(str(Path(__file__).with_name("finite.py")))
X,Y,Z,I,bp,kron,coordinates=[lib[k] for k in ("X","Y","Z","I","bp","kron","coordinates")]

def trial(beta):
    b=beta/2
    def site(i,h):
        ops=[I]*4
        ops[i]=h
        return kron(ops)
    x=[site(i,X) for i in range(4)]
    z=[site(i,Z) for i in range(4)]
    HA=.8*x[0]+.2*z[0]
    HB=.7*x[1]-.5*x[2]+.53*z[1]@z[2]
    HC=-.63*x[3]+.11*z[3]
    K1=.33*z[0]@z[1]
    K2=-.26*z[2]@z[3]+.17*z[1]@z[3]
    raw=.14*(z[0]+z[1])@(z[2]-z[3])
    E,Q=eigh(raw)
    clip=(Q*np.clip(E,-.24,.24))@Q.conj().T
    assert np.linalg.norm(raw-clip)>.1 and np.linalg.norm(HB@clip-clip@HB)>.1
    # raw and clip are each assigned the whole containing interval [0,3].
    F=HA+HB+HC
    H=F+K1+K2+clip
    H0=F+K2
    S1=bp(F,K2,b)
    S2=bp(H0,K1+clip,b)
    S3=bp(F+K1,K2+clip,b)
    S3i=np.linalg.inv(S3)
    def conj(U,A):return U@A@U.conj().T
    W=coordinates(F,b)[0]
    G=conj(S2,conj(S1,W))
    thermo=np.linalg.norm(G/np.linalg.norm(G)-coordinates(H,b)[0])
    assert thermo<1e-10
    wB=coordinates(HB[:8:2,:8:2],b)[0]
    wC=coordinates(HC[:2,:2],b)[0]
    inp=np.array([[1.+.25j,-.6],[.02j,.34]])
    def embed(A):return kron([A,wB,wC])
    U=expm(.71j*H)
    U0=expm(.71j*H0)
    UA=expm(.71j*HA[::8,::8])
    direct=conj(S3i,conj(U,conj(S2,conj(S1,embed(inp)))))
    reduced=conj(S1,embed(conj(UA,inp)))
    reduced=conj(U0@S2@U0.conj().T,reduced)
    reduced=conj(S3i@U@U0.conj().T,reduced)
    residual=np.linalg.norm(direct-reduced)/np.linalg.norm(direct)
    assert residual<1e-10
    print(f"beta={beta:g} reduced_map={residual:.3e} transport={thermo:.3e}")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for beta in (.3,1,2,4,6):trial(beta)
    print("PASS noncommuting clipped transport and reduced identity")
