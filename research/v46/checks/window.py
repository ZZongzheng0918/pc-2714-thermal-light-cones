"""Taper identities, shifted one-sided ramps and spatial cost estimates."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse

def tents(n,G):
    m=np.arange(-G,n+G+1)
    p=(np.arange(n+1)[None,:]-m[:,None])/G
    h=np.maximum(1-abs(p),0)
    k=h*p
    return m,h,k,h[:,0]@h[:,0]

def spline():
    yield "cuts G window_identity ramp_error mass_error scaled_second".split()
    for n in [1,2,3,6,9,16,19,30,47,64,99,131,202]:
        for G in [1,2,3,4,5,7,9,12,16,23,32,65]:
            m,h,k,c=tents(n,G)
            chi=h.T@h/c
            distance=np.arange(n+1)[:,None]-np.arange(n+1)[None,:]
            err=norm(G*(k.T@h-h.T@k)/c-chi*distance)
            assert err<1e-8
            x=np.arange(2*G+2)
            p=np.maximum(1-abs(np.arange(-G,G+1))/G,0)
            rv=x*(1-np.r_[np.correlate(p,p,"full")[2*G:]/c,0])
            b=np.r_[rv[1],np.diff(rv,2)]
            a=np.maximum(np.arange(n+1)[:,None]-np.arange(2*G+1)[None,:],0)@b
            e=norm(a-np.arange(n+1)*(1-chi[0,:]))
            bound=max(G**2*abs(b)/(1+np.arange(len(b))))
            assert e<2e-8 and abs(b.sum()-1)<1e-10 and bound<25
            yield n,G,err,e,abs(b.sum()-1),bound

def ramp():
    yield "cuts offset levels max_error terms".split()
    for n in [1,2,3,4,6,8,9,12,17,21,27,33,45,54,68,79,90,104,153,204]:
        for c in [0,1,2,3,4,5,6,7,8,9,11,16,23,34,52,75,100,204]:
            a=np.arange(n+1)
            kernel=np.zeros((n+1,n+1),dtype=np.int64)
            g=max(1,c)
            levels=0
            def add(g,m,w):
                # Count all translations by grouping actual shifted integer coordinates.
                for q in range(g):
                    J=(a-c+q)//g
                    I=(a+q)//g
                    for j in range(int(I.min()),int(I.max())+1):
                        rows=np.flatnonzero(J==j+m)
                        cols=np.flatnonzero(I==j)
                        if len(rows) and len(cols):
                            if c or m!=1:
                                assert rows.min()-cols.max()-1>=g
                            kernel[np.ix_(rows,cols)]+=w
            add(g,1,1)
            while g<n:
                add(g,2,2)
                add(g,3,1)
                g*=2
                levels+=1
            err=abs(kernel-np.maximum(a[:,None]-a[None,:]-c,0)).max()
            assert err==0
            yield n,c,levels,err,np.count_nonzero(kernel)

def pulse():
    # Two-level logical obstruction only. The physical one-step bound is not assumed.
    yield "power T gap speed steps angle overlap avg_speed endpoint_score joint_root central_cross output_shift".split()
    for k in range(4,36):
        T=2**k
        g=T*k*k
        v=k**.25
        angle=v/k**2
        U=np.array([[np.cos(angle),-np.sin(angle)],[np.sin(angle),np.cos(angle)]])
        A=np.diag([0.,g])
        H=np.diag([1.,0.])+np.eye(2)/k**6
        m=int(.25/angle)
        x=np.array([1.,0.])
        X=x.copy()
        avg=0.
        B=np.zeros_like(U)
        W=np.eye(2)
        for j in range(m):
            Y=U@X
            avg+=(Y@A@Y-X@A@X)/T
            B+=W.T@np.linalg.inv(H)@W+(U@W).T@np.linalg.inv(H)@(U@W)
            X=Y
            W=U@W
        avg/=m
        root=np.sqrt(x@np.linalg.inv(B/m)@x)
        y=np.ones(2)/np.sqrt(2)
        cross=y@U.T@(A@U-U@A)@y/T
        shift=abs(np.sin(angle))**2*k**2
        assert X[0]>.9 and abs(avg-k*k*np.sin(m*angle)**2/m)<1.e-8
        assert abs(cross-k*k*np.cos(angle)*np.sin(angle))<1.e-9
        yield k,T,g,v,m,angle,X[0],avg,y[0],root,cross,shift

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    a=p.parse_args()
    for f in [spline,ramp,pulse]:
        store(f.__name__,f(),a.save)
