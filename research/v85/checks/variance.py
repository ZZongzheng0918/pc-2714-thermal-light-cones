"""Independent R9-R12 variance and entropy check on a three-site chain.

Start with a physical single-site orbit. Produce eight signed spin responses
and use a three-leaf projective tree. A is the middle spin and B the last.
The stack is a diagnostic. It is not the large-volume receiver.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,store,chain,projection,gibbs,argparse
def adj(x):return x.conj().swapaxes(-1,-2)
def ent(x):
    v=np.linalg.eigvalsh(x)
    assert v.min()>-2e-9
    return (v*np.log(np.maximum(v,1e-200))).sum(axis=-1)
def g(x):
    return (1+x)*np.log1p(x)-x*np.log(np.maximum(x,1.e-250))

def study():
    yield ("case step h beta scale norm_ratio variance variance4 cost "
           "signed8 signed4 signed2 gap8 gap4 gap2 cap8 cap4 cap2 "
           "matrix_error binary_slack convexity_slack").split()
    for c in range(100):
        beta=.05+.6*((c*23+12)%100)/99
        h=.14+1.4*((c*19+3)%100)/99
        ops,J,fields=chain(3,2.5,h)
        H=sum(J.values())+sum(fields)
        E,U=np.linalg.eigh(H.real)
        o=gibbs(H,beta)
        X=1j*ops[0][1]@o
        def evolve(t,W):
            ph=np.exp(1j*t[...,None]*E)
            return U@((U.T@W@U)*ph[...,None]*ph.conj()[...,None,:])@U.T
        proj=[]
        for i in (1,2):
            p=projection(3,J,fields,list(range(i)),beta,steps=24)[0]
            proj.append(p@adj(p))
        p,q=proj
        tree=np.array([p@q,q-p@q,np.eye(64)-q])
        def leaf(Z):
            return (Z.reshape(*Z.shape[:-2],1,1,64)@adj(tree)).reshape(*Z.shape[:-2],3,8,8)
        dur=.6+4.7*((c*39+4)%100)/99
        times=.23+(np.arange(8)+.5)*dur/8
        B=tree[1]
        rx=leaf(evolve(times,X))[:,1,:,:]
        Z=ops[0][2]
        src=evolve(-times,((Z@rx-.5*rx@Z).reshape(8,64)@B.conj()).reshape(8,8,8))
        scale=(abs(src)**2).sum()/8
        src/=np.sqrt(scale)
        a=np.linalg.norm(src.mean(axis=0))**2
        assert 0<a<=1.000001
        emit=evolve(np.linspace(.23,.23+dur,100)[:,None],src)
        w=emit.mean(axis=1,keepdims=True)
        logA=-beta*h*ops[1][0][:4,:4]-np.log(2*np.cosh(beta*h))*np.eye(4)
        def density(V):
            m=leaf(V)
            R=np.stack((m@adj(m),adj(m)@m),axis=2)
            R=R.mean(axis=1)
            return np.trace(R.reshape(100,2,3,2,4,2,4),axis1=-4,axis2=-2)
        def cost(R):
            B=np.trace(R.reshape(100,2,3,2,2,2,2),axis1=-4,axis2=-2)
            return (ent(R)-ent(B)-np.trace(R@logA,axis1=-2,axis2=-1).real).sum(axis=(1,2))/a
        total=density(w)
        measured=cost(total)
        assert measured.min()>-1.e-8
        values=[];gaps=[];caps=[];variances=[];errs=[]
        for num in (8,4,2):
            sub=emit.reshape(100,num,-1,8,8).mean(axis=2)
            m,dev=density(sub),density(sub-w)
            err=abs(m-dev-total).max(axis=(1,2,3,4))
            errs.append(err)
            assert err.max()<1.e-10
            v=(abs(sub[0]-w[0])**2).sum()/num/a
            variances.append(v)
            signed=cost(m)-cost(dev)
            gap=measured-signed
            cap=2*g(v)
            assert gap.min()>-1.e-8 and gap.max()<=cap+1.e-8
            values.append(signed);gaps.append(gap);caps.append(cap)
        assert variances[0]+1.e-10>=variances[1]>=variances[2]-1.e-10
        assert abs(variances[0]+1-1/a)<1.e-8
        for i in range(100):
            q=[x[i] for x in gaps]
            yield [c,i,h,beta,scale,a,variances[0],variances[1],measured[i],
                   *[x[i] for x in values],*q,*caps,max(x[i] for x in errs),
                   min(t-b for t,b in zip(caps,q)),min(q)]
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("variance",study(),p.parse_args().record)
