"""Adaptive maximization of the full instantaneous signed prefix current.

The search is over the Hermitian Gibbs unit sphere, with all couplings and
all proper prefixes included. Its spectral ceiling and its direct traces
are evaluated independently. The Laplace moments are integrated exactly.
This does not impose the orbit constraint or give a volume asymptotic.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from base import np, norm, chain, tensor, store, argparse, X, Y, Z, I


def adj(a):
    return a.conj().swapaxes(-2,-1)


def inner(a,b):
    return (a.conj()*b).real.sum(axis=(-2,-1))


def words(n):
    # Prefix through k consists of the first 4**k real directions.
    letters=(I,X,Y,Z)
    P=np.array([tensor([letters[(i//4**k)%4] for k in range(n)])
                for i in range(4**n)])
    return P, np.any(P.imag!=0,axis=(1,2))


def solve_prefix(gamma,n):
    """Independent real SLD projection in physical coordinates."""
    data={}
    for i in range(n):
        a,b=2**i,2**(n-i)
        rho=gamma.reshape(a,b,a,b).trace(axis1=1,axis2=3)
        e,U=np.linalg.eigh(rho)
        assert e.min()>0.
        data[i]=U,e[:,None]+e,np.eye(b)
    def project(i,G):
        if i>=n:
            return G
        U,den,B=data[max(i,0)]
        a,b=len(U),len(B)
        rhs=(G@gamma+gamma@G).reshape(-1,a,b,a,b).trace(axis1=2,axis2=4)
        C=U@((U.T@rhs@U)/den)@U.T
        return np.kron(C,B)
    return project


def maximize(H,pur,P,odd,n,group):
    D=4**n
    feat=(P@pur).reshape(D,-1)
    gram=(feat.conj()@feat.T).real
    L=np.linalg.cholesky((gram+gram.T)/2)
    basis=(np.linalg.solve(L,np.eye(D))@P.reshape(D,-1)).reshape(P.shape)
    F=(basis@pur).reshape(D,-1)
    error=abs((F.conj()@F.T).real-np.eye(D)).max()
    assert error<1.e-8
    # For the real skew generator K, the current matrix is K A - A K,
    # A=sum of the proper prefix projections. Real and imaginary Pauli
    # words are the two off-diagonal blocks under complex conjugation.
    even=~odd
    A=sum(np.arange(D)<4**i for i in range(1,n))
    O=basis[odd]
    K=(F[even].conj()@(1j*(H@O-O@H)@pur).reshape(len(O),-1).T).real
    M=K*(A[odd][None,:]-A[even][:,None])
    cap=np.linalg.svd(M,compute_uv=False)[0]
    k=np.arange(1,len(O)+1)
    y=np.cos(.37*k*k)+np.sin((group+1.5)*k)
    y/=norm(y)
    initial=prev=norm(M@y)
    coeff=np.empty((100,D))
    obs=[]
    for step in range(100):
        x=M@y
        x/=norm(x)
        y=M.T@x
        y/=norm(y)
        value=x@M@y
        res=norm(M@y-value*x)
        assert prev-1.e-10<=value<=cap+1.e-10
        prev=value
        coeff[step,even]=x/np.sqrt(2.)
        coeff[step,odd]=y/np.sqrt(2.)
        obs.append((step,initial,cap,value,value/cap,res))
    G=(coeff@basis.reshape(D,-1)).reshape(100,len(H),len(H))
    return G,np.array(obs),error


def check(G,H,pur,ops,J,obs,n,beta):
    sol=solve_prefix(pur@pur.T,n)
    q=[sol(i,G) for i in range(n+1)]
    delta=[(q[i+1]-q[i])@pur for i in range(n)]
    zed=[op[2].diagonal().real for op in ops]
    dim=len(H)
    dG=1j*(H@G-G@H)
    unit_error=abs(inner(G@pur,G@pur)-1.)
    direct=-2*sum(inner(q[i]@pur,dG@pur) for i in range(1,n))
    spectral_error=abs(direct-obs[:,3])
    total=np.zeros(100)
    absolute=np.zeros(100)
    gains={}
    array={}
    right_error=np.zeros(100)
    old_ratio=np.zeros(100)
    for i in range(1,n):
        cut=np.zeros(100)
        for d in (1,2,4):
            if d>=n:
                continue
            # x,y are zero-based. i is a prefix cardinality, so y>=i.
            left=list(range(max(i-2*d+1,0),i))
            right=list(range(i,min(i+2*d-1,n)))
            rectangles=[(left,[y for y in right if y-i+1>=d]),
                        ([x for x in left if i-x>=d],
                         [y for y in right if y-i+1<d])]
            v=q[i]-q[max(0,i-2*d)]
            shell=np.zeros_like(H)
            send={}
            for xs,ys in rectangles:
                if not xs or not ys:
                    continue
                # Exact Gram of normalized left fields under the rectangle
                # Laplace measure. Its exponential starts at min(ys)-max(xs).
                dist=max(xs)-np.array(xs)
                D0=min(ys)-max(xs)
                gram=(d/(D0+dist[:,None]+dist))**2.5/d
                C=np.stack([1j*(zed[x][:,None]-zed[x])*v for x in xs])
                early=sol(i-2*d,C.reshape(-1,dim,dim)).reshape(C.shape)
                def energy(C):
                    f=(C@pur).reshape(len(xs),100,-1)
                    return np.einsum("ab,atk,btk->t",gram,f.conj(),f,
                                     optimize=True).real
                gains[d]=gains.get(d,0.)+energy(C)/d**2
                se=energy(early)
                sy=inner(v@pur,v@pur)*(d/D0)**2.5
                old_ratio=np.maximum(old_ratio,np.sqrt(np.maximum(se,0.)/
                                                        np.maximum(sy,1.e-20)))
                for y in ys:
                    alpha=(y-np.array(xs,dtype=float))**(-2.5)
                    shell+=sum(J[x,y].real for x in xs)
                    pre=np.tensordot(alpha,C,axes=1)
                    rem=np.tensordot(alpha,C-early,axes=1)
                    send[y]=(pre,rem)
            if not send:
                continue
            R=q[min(i+2*d,n)]-q[i]
            val=2*inner(R@pur,(1j*(shell@v-v@shell))@pur)
            total+=val
            cut+=val
            absolute+=abs(val)
            sign=np.where(val<0.,-1.,1.)[:,None,None]
            for y,(pre,rem) in send.items():
                for z in range(i,y+1):
                    key=z,y-z,d
                    a,b=array.get(key,(0.,0.))
                    array[key]=a+sign*pre,b+sign*rem
        err=abs(cut+2*inner(q[i]@pur,dG@pur))
        right_error=np.maximum(right_error,err)
    lag_sum=np.zeros(100)
    gain2=sum(gains.values())
    later_ratio=np.zeros(100)
    cross_ratio=np.zeros(100)
    square_ratio=np.zeros(100)
    for r in range(n-1):
        square=np.zeros(100)
        cross={}
        for z in range(1,n-r):
            ds=[d for d in gains if (z,r,d) in array]
            if not ds:
                continue
            L=sum(array[z,r,d][0] for d in ds)
            y=z+r
            product=L*zed[y]
            projected=sol(z+1,product)
            lag_sum+=2*inner(delta[z],projected@pur)
            s=inner(L@pur,L@pur)
            square+=s
            if r>0:
                t=inner(projected@pur,projected@pur)
                later_ratio=np.maximum(later_ratio,(1+r)**1.5/beta*
                                        np.sqrt(t/np.maximum(s,1.e-20)))
            retained={d:array[z,r,d][1]@pur for d in ds}
            for d in ds:
                for D in ds:
                    if d<D:
                        value=abs(inner(retained[d],retained[D]))
                        cross[d,D]=cross.get((d,D),0.)+value
        for (d,D),v in cross.items():
            den=d/D*np.sqrt(gains[d]*gains[D])
            cross_ratio=np.maximum(cross_ratio,v/np.maximum(den,1.e-12))
        square_ratio=np.maximum(square_ratio,square/(1.+gain2))
    lag_error=abs(absolute-lag_sum)
    shell_error=abs(total-direct)
    assert max(a.max() for a in [unit_error,spectral_error,shell_error,
                                 lag_error,right_error])<1.e-8
    return np.column_stack((direct,absolute,gain2,square_ratio,old_ratio,
                            later_ratio,cross_ratio,unit_error,spectral_error,
                            shell_error,right_error,lag_error))


def study():
    yield ("case step n h beta initial ceiling value saturation residual "
           "direct absolute gain2 square_ratio old_ratio later_ratio "
           "cross_ratio unit_error spectral_error shell_error cut_error "
           "lag_error gram_error").split()
    stacks={n:words(n) for n in (4,5)}
    for case in range(100):
        group=case//2
        n=5 if group%10==0 else 4
        h=.15+.82*((group*17+5)%50)/49
        beta=(.38+.47*((group*31+11)%50)/49 if case%2 else
              .02+.23*((group*31+11)%50)/49)
        ops,J,fields=chain(n,2.5,h)
        H=(sum(J.values())+sum(fields)).real
        e,U=np.linalg.eigh(H)
        p=np.exp(-beta*(e-e.min()))
        pur=U*np.sqrt(p/p.sum())
        G,obs,err=maximize(H,pur,*stacks[n],n,group)
        vals=check(G,H,pur,ops,J,obs,n,beta)
        for row,v in zip(obs,vals):
            yield [case,row[0],n,h,beta,*row[1:],*v,err]


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--record",action="store_true")
    store("current",study(),p.parse_args().record)
