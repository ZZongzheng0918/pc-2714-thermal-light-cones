from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

from itertools import product
from scipy.integrate import solve_ivp

def dressing():
    yield "sites field beta split transport_error ratio_error initial_gradient final_gradient".split()
    for n in (3,4,5):
        for h in (.5,1.1):
            ops,bonds,field=chain(n,2.5,h)
            H=sum(bonds.values())+sum(field)
            for b in (.37,1.22):
                for cut in range(1,n):
                    K=sum(B for (i,j),B in bonds.items() if i<cut<=j)
                    F=H-K
                    rho=gibbs(H,b)
                    split=gibbs(F,b)
                    def rhs(u,S):
                        E,U=np.linalg.eigh(F+u*K)
                        t=b*(E[:,None]-E)/4
                        g=np.ones_like(t)
                        np.divide(np.tanh(t),t,out=g,where=t!=0)
                        G=U@(g*(dag(U)@K@U))@dag(U)
                        return (-.25*b*G@S.reshape(H.shape)).ravel()
                    sol=solve_ivp(rhs,(0.,1.),np.eye(2**n,dtype=complex).ravel(),
                                  method='DOP853',rtol=1e-10,atol=1e-12)
                    assert sol.success
                    S=sol.y[:,-1].reshape(H.shape)
                    c=norm(S@split@dag(S))
                    terr=norm(S@split@dag(S)-c*rho)
                    A=ops[0][1]+.25*ops[1][2]
                    v=A@split
                    V=ops[-1][2]@S@v@dag(S)
                    rel=c*ops[-1][2]@S@A@np.linalg.inv(S)
                    err=norm(V-rel@rho)
                    assert max(terr,err)<1e-8
                    yield n,h,b,cut,terr,err,norm(F@v-v@F),norm(H@V-V@H)

def band():
    yield "sites field beta radius retained reflected error moment".split()
    rng=np.random.default_rng(1092)
    for n in (2,3,4,5):
        for h in (.3,.8):
            op,bonds,field=chain(n,2.5,h)
            E,U=np.linalg.eigh(sum(field)+sum(bonds.values()))
            d=E[:,None]-E
            for b in (.5,1.5):
                prob=np.exp(-b*(E-min(E)))
                prob/=prob.sum()
                v=rng.normal(size=d.shape)+1j*rng.normal(size=d.shape)
                v/=norm(v)
                for r in (.1,.5,1.,2.):
                    w=np.where(abs(d)<=r,v,0.)
                    A=w/np.sqrt(prob)
                    retain=norm(w)**2
                    refl=norm(A*np.sqrt(prob[:,None]))**2
                    err=norm(w-v)
                    mom=norm(d*v)
                    assert refl<=np.exp(b*r)*retain+1e-10 and err*r<=mom+1e-10
                    yield n,h,b,r,retain,refl,err,mom

def spreading():
    yield "sites beta slope second fourth clipped lost upper".split()
    for n in range(2,7):
        for beta in (.4,1.25):
            ops,terms,field=chain(n,2.5,.8)
            root=gibbs(sum(terms.values())+sum(field),beta)
            for slope in (.3,1.,2.):
                matrices=[(x+1j*slope*y+.21*z)/np.sqrt(n) for x,y,z in ops]
                vals=[]
                for signs in product((-1.,1.),repeat=n):
                    A=sum(e*m for e,m in zip(signs,matrices))
                    V=A@root
                    u,s,v=np.linalg.svd(A,full_matrices=False)
                    cap=1.2
                    Y=(u*np.minimum(s,cap))@v@root
                    vals.append((norm(V)**2,norm(dag(A)@V)**2,norm(Y)**2,norm(Y-V)**2))
                second,fourth,clip,lost=np.mean(vals,axis=0)
                upper=fourth/cap**2
                assert lost<=upper+1e-10
                assert abs(second-sum(norm(m@root)**2 for m in matrices))<1e-10
                yield n,beta,slope,second,fourth,clip,lost,upper

def conjugation():
    yield "sites theta beta involution difference gradient weighted_error".split()
    for n in (2,3,4,5,6):
        ops,bonds,field=chain(n,2.5,.67)
        H=sum(bonds.values())+sum(field)
        X0,Y0,Z0=ops[0]
        # Keep the filtered part exactly disjoint to check the sign and factor.
        B=sum(t[2]+.2*t[1] for t in ops[1:])/(n-1)
        E=.5*(X0@B+B@X0)
        for theta in (.18,.08,.04,.01):
            W=unitary(E,theta)
            plus=W@Z0@dag(W)
            minus=dag(W)@Z0@W
            error=norm((plus-minus)/(4*theta)-Y0@B,2)
            invol=norm(plus@plus-np.eye(len(H)),2)
            assert error<theta**2 and invol<1e-10
            for beta in (.3,1.):
                vals,U=np.linalg.eigh(H)
                prob=np.exp(-beta*(vals-min(vals)))
                prob/=prob.sum()
                p=.1
                k=1/(.5-p)
                D=dag(U)@plus@U
                weight=(prob**(-p))[:,None]*D
                left=norm(np.linalg.svd(weight*np.sqrt(prob),compute_uv=False),k)
                right=norm(np.linalg.svd(D*(prob**(1/k)),compute_uv=False),k)
                assert left<=norm(weight*prob**p,2)+1e-10 and abs(right-1)<1e-10
                yield n,theta,beta,invol,error,norm(H@plus-plus@H,2),abs(right-1)

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("dressing",dressing(),a.save)
    store("band",band(),a.save)
    store("spreading",spreading(),a.save)
    store("conjugation",conjugation(),a.save)
