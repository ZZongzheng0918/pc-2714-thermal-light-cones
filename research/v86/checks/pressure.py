"""Common conditional pressure and signed generation on a three-spin chain.

This small observation map tests the identities. It has two complementary
projections and a single receiver. It does not implement a fast sequence.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,store,chain,gibbs,norm,dag,argparse

def adj(x):
    return x.conj().swapaxes(-1,-2)

def ent(x):
    v=np.linalg.eigvalsh(x)
    assert v.min()>-1.e-9
    return (v*np.log(np.maximum(1.e-200,v))).sum(axis=-1)

def witness(X,gamma,cap):
    # act on the purification X, whose rows refer to AB
    R=X@dag(X)
    m=np.trace(R).real
    B=np.trace(R.reshape(2,2,2,2),axis1=0,axis2=2)
    sig=np.kron(gamma,B)
    u,d,v=np.linalg.svd(X,full_matrices=False)
    s,T=np.linalg.eigh(sig)
    assert m>1e-12 and s.min()>0
    value=ent(R)-np.trace(R@(T*np.log(s))@dag(T)).real
    gap=np.log(np.maximum(1.e-250,d*d))[None,:]-np.log(s)[:,None]
    Z=dag(T)@X@dag(v)
    raw=np.sum(abs(Z)**2*gap)
    high=np.sum(abs(Z)**2*np.maximum(gap-cap,0))
    neg=np.sum(abs(Z)**2*np.maximum(-gap,0))
    clipped=T@(Z*np.clip(gap,0,cap))@v
    check=abs(np.vdot(clipped,X).real-value-neg+high)
    assert max(check,abs(value-raw))<1.e-9 and neg<=m+1.e-9
    assert high<=np.exp(-cap)*2*m/np.linalg.eigvalsh(gamma).min()+1.e-9
    return value,clipped,neg,high,check

def study():
    yield ("case step h beta t time first last integrated_first integrated_last "
           "common signed8 signed4 signed2 log_gap cap8 cap4 cap2 neg high "
           "witness_error amp_error sign_error").split()
    nodes,weights=np.polynomial.legendre.leggauss(100)
    for c in range(100):
        h=.14+1.3*((17*c+3)%100)/99
        beta=.03+.55*((23*c+7)%100)/99
        ops,J,fields=chain(3,2.5,h)
        H=sum(fields)+sum(J.values())
        Om=gibbs(H,beta)
        G=gibbs(h*np.array([[0.,1.],[1.,0.]]),beta)
        G=G@G
        xi=(1j*ops[0][1]@Om).ravel()
        L=np.kron(H,np.eye(8))-np.kron(np.eye(8),H.T)
        K=1j*L
        X=np.array([(np.kron(z.reshape(2,2),np.eye(4))@Om).ravel() for z in np.eye(4)])
        O=np.linalg.qr(X.T)[0]
        P=O@dag(O);Q=np.eye(64)-P
        assert norm(Q@xi)<1.e-12
        def evolve(H):
            d,V=np.linalg.eigh(H)
            def f(t,x):
                return (np.exp(1j*np.array(t)[...,None]*d)*((x@V.conj())))@V.T
            return f
        U,up,uq=[evolve(A) for A in (L,P@L@P,Q@L@Q)]
        t=(.54+4.76*((c*29+6)%100)/99)*(-1 if c%2 else 1)
        times=t*(.42+.58*(np.arange(8)+.5)/8)
        def receive(y):
            return (y@Q.T).reshape(*y.shape[:-1],8,8)
        def mat(y):
            return y.reshape(*y.shape[:-2],2,4,8).swapaxes(-3,-2).reshape(*y.shape[:-2],4,16)
        W=mat(receive(U(times,xi)))
        mean=W.mean(axis=0)
        a=norm(mean)**2
        assert a>1.e-8
        W=W/np.sqrt(a); mean=mean/np.sqrt(a)
        cap=np.log(2/np.linalg.eigvalsh(G).min())+1.
        common,T,neg,high,err=witness(mean,G,cap)
        def mix(Y):
            R=(Y@adj(Y)).mean(axis=0)
            B=np.trace(R.reshape(2,2,2,2),axis1=0,axis2=2)
            s,C=np.linalg.eigh(G)
            return ent(R)-ent(B)-np.trace(R@np.kron((C*np.log(s))@dag(C),np.eye(2))).real
        vals=[];bounds=[]
        for n in (8,4,2):
            block=W.reshape(n,-1,4,16).mean(axis=1)
            noise=block-mean
            val=mix(block)-mix(noise)
            b=norm(noise)**2/n
            bound=(1+b)*np.log1p(b)-b*np.log(max(b,1.e-250))
            assert -1.e-9<=common-val<=bound+1.e-9
            vals.append(val);bounds.append(bound)
        gap=np.log1p(common)-np.log1p(max(0,min(vals)))
        assert -1.e-10<=gap<=max(bounds)+1.e-9
        s=times[None,:]*(nodes[:,None]+1)/2
        r=times[None,:]-s
        K0=Q@K@P
        def trial(gen1,gen2):
            A=gen2(r,gen1(s,xi)@K0.T)
            inc=mat(receive(A))*times[None,:,None,None]/(2*np.sqrt(a))
            avg=inc.mean(axis=1)
            net=(weights@avg.reshape(100,-1)).reshape(4,16)
            curr=(avg.reshape(100,-1)@T.ravel().conj()).real
            return curr,norm(net-mean),abs(curr@weights-common-neg+high)
        f,err1,j1=trial(up,U)
        l,err2,j2=trial(U,uq)
        assert max(err1,err2,j1,j2)<3.e-10
        for k in range(100):
            yield [c,k,h,beta,t,(nodes[k]+1)/2,f[k],l[k],f@weights,l@weights,
                   common,*vals,gap,*bounds,neg,high,err,max(err1,err2),max(j1,j2)]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("pressure",study(),p.parse_args().record)
