"""Thermal cuts and the derivative of a Gibbs-dressed crossing."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import (np, dag, norm, store, argparse, chain, transport, cut_basis, gibbs, action, selected)
from scipy.linalg import expm_frechet
def change(S,V):
    return S@V@dag(S)
def stiffness(F,E,beta):
    e,V=np.linalg.eigh(F)
    arg=(e[:,None]-e[None,:])*(beta/4)
    mult=np.ones_like(arg)
    np.divide(np.tanh(arg),arg,where=arg!=0,out=mult)
    return -beta/4*V@(mult*(dag(V)@E@V))@dag(V)
def response(F,E,beta,s,sig):
    t=1j*s
    U,dU=expm_frechet(t*F,t*E)
    k=stiffness(F,E,beta)
    A=lambda x:k@x+x@k
    bare=dU@sig@dag(U)+U@sig@dag(dU)
    return bare+change(U,A(sig))-A(change(U,sig)),bare

def variation():
    yield "n h beta mix time path_error bare_error response_error right_field_error".split()
    rng=np.random.default_rng(7108)
    for n in (3,4):
        for h in (.47,1.13):
            ops,bonds,fields=chain(n,2.5,h)
            F=sum(fields)
            for beta in (.4,1.6):
                for mix in (0,1):
                    E=bonds[0,n-1]
                    if mix:
                        E=.66*E+.34*ops[0][1]@ops[n-1][2]*(n-1)**(-2.5)
                    sender=rng.standard_normal((2,2))+1j*rng.standard_normal((2,2))
                    z=np.kron(sender/norm(sender),gibbs(sum(fields[1:])[:2**(n-1),:2**(n-1)],beta))
                    step=.0003
                    S1=transport(F,step*E,beta)
                    S2=transport(F,-step*E,beta)
                    pe=norm((S1-S2)/(2*step)-stiffness(F,E,beta))
                    for s in (-1.,-.39,-.04,.04,.39,1.):
                        def full(a,S):
                            return change(np.linalg.inv(S),action(F+a*E,s,change(S,z)))
                        deriv=(full(step,S1)-full(-step,S2))/(2*step)
                        exact,bare=response(F,E,beta,s,z)
                        field,_=response(F,ops[-1][2],beta,s,z)
                        err=norm(deriv-exact)
                        assert max(pe,err)<2e-7 and norm(field)<3e-12
                        yield n,h,beta,mix,s,pe,norm(deriv-bare),err,norm(field)

def paths():
    yield "n beta field mix scale nonnest path_distance static_error quadratic_ratio".split()
    for n in (3,4):
        for h in (.48,.91):
            ops,bonds,fields=chain(n,2.5,h)
            for mix in (0,1):
                base={k:.7*c+.3*ops[k[0]][1]@ops[k[1]][0]/(k[1]-k[0])**2.5 for k,c in bonds.items()} if mix else bonds
                for beta in (.53,1.38):
                    prev=None
                    for scale in (.8,.4,.2,.1,.05,.025):
                        gs={k:scale*c for k,c in base.items()}
                        A=cut_basis(gs,fields,beta,1)
                        B=cut_basis(gs,fields,beta,n-1)
                        leak=A-B@(dag(B)@A)
                        nonnest=norm(leak,2)
                        X=sum(c for (i,j),c in gs.items() if i==0 and j<n-1)
                        Y=sum(c for (i,j),c in gs.items() if i>0 and j==n-1)
                        Z=gs[0,n-1]
                        F=sum(fields)+sum(c for (i,j),c in gs.items() if i>0 and j<n-1)
                        S=transport(F+Y,X+Z,beta)@transport(F,Y,beta)
                        T=transport(F+X,Y+Z,beta)@transport(F,X,beta)
                        dist=norm(S-T)
                        G=gibbs(F+X+Y+Z,beta)
                        err=max(norm(selected(G,C,False)) for C in (A,B))
                        ratio=1. if prev is None else prev/max(dist,1e-17)
                        assert err<2e-9 and nonnest<=10*dist+1e-9 and (scale>.05 or ratio>3.3)
                        prev=dist
                        yield n,beta,h,mix,scale,nonnest,dist,err,ratio

def bands():
    from base import cases
    yield "n mix h beta sign time ranks scaled_mean scaled_min finite_ratio small_ratio".split()
    for (n,mix,h,beta),H,th,cuts,init in cases():
        en,V=np.linalg.eigh(H)
        N=len(en)
        A=(n-1)*np.eye(N*N)-sum(P@dag(P) for P in cuts)
        states=np.kron(V,V.conj())
        for sign in (-1,1):
            ev=sign*(en[:,None]-en[None,:]).ravel()
            for ref in (1.,2.5,6.):
                # Choose an occupied pair of bands symmetric about zero.
                g=min(ev[ev>1e-6],key=lambda x:abs(x-.65/ref))
                time=.65/g
                if time<1.:
                    g=max(ev[(ev>1e-6)&(ev<=.65)])
                    time=.65/g
                pos=(time*ev>=.25)&(time*ev<=1.)
                neg=(-time*ev>=.25)&(-time*ev<=1.)
                L,R=states[:,pos],states[:,neg]
                diff=ev[None,neg]-ev[pos,None]
                cross=dag(L)@A@R
                J=1j*diff*cross
                left,sv,right=np.linalg.svd(J,full_matrices=False)
                # Use the singular vectors maximizing the real summed current.
                values=[]
                for P in cuts:
                    q=dag(L)@(R-P@(dag(P)@R))
                    values.append(np.vdot(left[:,0],(1j*diff*q)@right[0].conj()))
                assert abs(sum(values)-sv[0])<2e-11
                def test(dt):
                    error=norm(J-np.expm1(1j*dt*diff)*cross/dt,2)
                    return error*time**2/(2*dt*(n-1))
                ratios=test(1.),test(.02)
                assert max(ratios)<1+1e-10 and time>=1-1e-10
                yield n,mix,h,beta,sign,time,len(sv),time*sv[0]/(n-1),time*min(np.real(values)),*ratios

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("paths",paths(),a.save)
    store("variation",variation(),a.save)
    store("bands",bands(),a.save)
