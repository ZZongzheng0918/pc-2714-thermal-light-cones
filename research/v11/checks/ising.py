"""Small, independent checks of identities in research note 11. No asymptotic claims."""
from __future__ import print_function
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from math import cos, cosh, sin, sqrt
from functools import reduce
from scipy.integrate import solve_ivp

norm = np.linalg.norm
dag = lambda a: a.conj().T
I = np.eye(2, dtype=complex)
X = np.array([[0.,1.],[1.,0.]], complex)
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.]).astype(complex)
def tensor(seq):
    return reduce(np.kron, seq)
def gibbs(H,beta):
    vals,U = np.linalg.eigh(H)
    ex = np.exp(-beta*(vals-min(vals))*.5)
    return (U*ex).dot(dag(U))/norm(ex)
def unitary(H,t):
    vals,U = np.linalg.eigh(H)
    return (U*np.exp(1j*t*vals)).dot(dag(U))
def transport(F,K,beta):
    n = F.shape[0]
    def rhs(u,mat):
        vals,U = np.linalg.eigh(F+u*K)
        x = (beta/4.)*(vals[:,None]-vals[None,:])
        kernel = np.ones_like(x)
        np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
        G = U.dot(kernel*dag(U).dot(K).dot(U)).dot(dag(U))
        return (-beta/4.*G.dot(mat.reshape(n,n))).ravel()
    sol = solve_ivp(rhs,(0.,1.),np.eye(n,dtype=complex).ravel(),
                    rtol=1e-11,atol=1e-13)
    assert sol.success
    return sol.y[:,-1].reshape(n,n)

def tangent(K,Xb,beta):
    vals,U=np.linalg.eigh(K)
    x=(beta/4)*(vals[:,None]-vals[None,:])
    kernel=np.ones_like(x)
    np.divide(np.tanh(x),x,out=kernel,where=(x!=0))
    return (-beta/4)*U@(kernel*(dag(U)@Xb@U))@dag(U)
def br(H,V):
    return H@V-V@H
def sym(H,V):
    return H@V+V@H
def action(H,t,V):
    U=unitary(H,t)
    return U@V@dag(U)
def chain(n,alpha,h):
    ops=[[tensor([P if i==j else I for j in range(n)]) for P in (X,Y,Z)] for i in range(n)]
    bonds={(i,j):(ops[i][2]@ops[j][2])/(j-i)**alpha for i in range(n) for j in range(i+1,n)}
    return ops,bonds,[h*a for a,_,_ in ops]
def cut_basis(bonds,fields,beta,k):
    n=len(fields)
    da,dr=2**k,2**(n-k)
    F=sum(fields)+sum(g for (i,j),g in bonds.items() if not i<k<=j)
    V=sum(g for (i,j),g in bonds.items() if i<k<=j)
    S=transport(F,V,beta)
    right=sum(fields[k:])+sum(g for (i,j),g in bonds.items() if i>=k)
    R=gibbs(right[:dr,:dr],beta)
    q=np.column_stack([(S@np.kron(a,R)@dag(S)).ravel() for a in np.eye(da**2).reshape(-1,da,da)])
    return np.linalg.qr(q)[0]
def blocks(beta,alpha,h,t):
    n,a,b=5,1,4
    ops,bonds,fields=chain(n,alpha,h)
    ac={(i,j):g for (i,j),g in bonds.items() if i<a and j>=b}
    E=sum(ac.values())
    W=sum(fields[a:b])
    fs=[v if i<a or i>=b else 0*v for i,v in enumerate(fields)]
    bs={k:v for k,v in bonds.items() if k not in ac}
    K=sum(fs)+sum(bs.values())
    H=sum(fields)+sum(bonds.values())
    om=gibbs(K,beta)
    P=cut_basis(bs,fs,beta,a)
    Pout=cut_basis(bs,fs,beta,b)
    z=action(H,-.37,ops[0][1]@gibbs(H,beta))
    ini=(P@(dag(P)@z.ravel())).reshape(K.shape)
    Yt=action(K,t,ini)
    errors=[norm(Yt.ravel()-Pout@(dag(Pout)@Yt.ravel()))]
    # The diagonal B-sectors have a common right Gibbs line within each sector.
    idx=np.arange(2**n).reshape(2**a,-1,2**(n-b))
    R=gibbs((sum(fs[a:])+sum(v for (i,j),v in bs.items() if i>=a))[:16,:16],beta)
    F=[]
    for s in range(8):
        rs=R[2*s:2*s+2,2*s:2*s+2]
        ii=idx[:,s,:].ravel()
        u=Yt[np.ix_(ii,ii)]
        v=np.einsum("ijkl,jl->ik",u.reshape(2,2,2,2),rs.conj())/norm(rs)**2
        F.append(v)
        errors.append(norm(u-np.kron(v,rs)))
    singles=[]
    Dlist=[]
    for i in range(a,b):
        Xi=ops[i][0]
        Bi=tangent(K,Xi,beta)
        Dlist.append(Bi)
        def residual(U,L=K,Bi=Bi):
            return br(Xi,U)+sym(br(L,Bi),U)
        errors.append(norm(residual(om)))
        singles.append(residual(Yt))
        K0=K-sum(bs[u,i] for u in range(a))
        B0=tangent(K0,Xi,beta)
        T=residual(Yt,K0,B0)
        for s in range(8):
            q=s^(1<<(b-1-i))
            ii,jj=idx[:,s,:].ravel(),idx[:,q,:].ravel()
            rs=R[2*s:2*s+2,2*s:2*s+2]
            L=(Xi+br(K0,B0))[np.ix_(jj[:2],ii[:2])]
            errors.append(norm(T[np.ix_(jj,ii)]-np.kron(F[s]-F[q],L@rs)))
    pairs=[br(ops[a+i][0],sym(Dlist[j],Yt))+br(ops[a+j][0],sym(Dlist[i],Yt))
           for i in range(3) for j in range(i+1,3)]
    for xs in (pairs,singles):
        errors.append(abs(norm(sum(xs))**2-sum(norm(v)**2 for v in xs)))
    D=h*sum(Dlist)
    defect=br(H,Yt+sym(D,Yt))-(br(K,Yt)+sym(D,br(K,Yt)))
    rhs=h*sum(singles)+br(E,Yt)+br(W,sym(D,Yt))+sym(D,br(E,Yt))+sym(br(E,D),Yt)
    errors.append(norm(defect-rhs))
    assert max(errors)<2.e-9,errors
    print("buffer beta %.2f alpha %.2f h %.2f t %.2f  max_identity_error %.3g  flip_rms %.6f" %
          (beta,alpha,h,t,max(errors),norm(sum(singles))))

def response(beta,alpha,t):
    n=5
    ops,bonds,fields=chain(n,alpha,1.)
    K=sum(bonds.values())
    omega=gibbs(K,beta)
    A=ops[0][0]
    energy=K.diagonal().real
    gaps=energy[:,None]-energy[None,:]
    L=1j*t*gaps
    # integral of exp(i*s*gaps), continuous also at zero
    U=t*np.exp(L/2)*np.sinc(t*gaps/(2*np.pi))
    At=action(K,t,A)
    z=At@omega
    for start in (0,2):
        Ws=[f if i>=start else 0*f for i,f in enumerate(fields)]
        V=sum(Ws)
        dA=1j*br(U*V,At)
        DO=sym(tangent(K,V,beta),omega)  # trace derivative vanishes
        k=2
        def evaluate(h):
            H=K+h*V
            base=cut_basis(bonds,[h*f for f in Ws],beta,k)
            P=base@dag(base)
            a=action(H,t,A)
            v=(a@gibbs(H,beta)).ravel()
            return P,a,v-P@v
        P,_,_=evaluate(0.)
        step=1.e-5
        P1,a1,z1=evaluate(step)
        P2,a2,z2=evaluate(-step)
        dz=(dA@omega+At@DO).ravel()
        predicted=dz-P@dz-(P1-P2)@z.ravel()/(2*step)
        errs=[norm(dA-(a1-a2)/(2*step)),norm(predicted-(z1-z2)/(2*step))]
        if start>0:
            errs.append(norm(P@(dA@omega).ravel()))
        # Absolute and signed propagation are different operations.
        for b in range(1,n):
            Xb=fields[b]
            G=Xb+br(K,tangent(K,Xb,beta))
            raw=(br(Xb,z)+sym(br(K,tangent(K,Xb,beta)),z))
            errs.append(norm(raw-br(G,At)@omega))
            g=1./b**alpha
            D=sum(ops[l][2]/abs(l-b)**alpha for l in range(n) if l!=b)
            analytic=(np.eye(2**n)-ops[b][2]@np.diag(np.tanh(beta/2*D.diagonal())))@Xb
            errs.append(norm(G-analytic))
            assert norm(raw)>=2*(1.-np.tanh(beta/2*norm(D,2)))*abs(np.sin(2*t*g))-1.e-11
        assert max(errs)<1.e-7,errs
        print("response beta %.2f alpha %.2f t %.2f sites %d..4  derivative_norm %.6f  max_error %.3g" %
              (beta,alpha,t,start,norm(predicted),max(errs)))

def samples(beta,alpha,h,B):
    n=5
    r=n-1
    ops,bonds,fields=chain(n,alpha,h)
    H=sum(fields)+sum(bonds.values())
    A=ops[0][1]
    z=A@gibbs(H,beta)
    P=cut_basis(bonds,fields,beta,2)  # m=1, sole cut immediately after site 1
    vals,U=np.linalg.eigh(H)
    gaps=(r*(vals[:,None]-vals[None,:])).ravel()
    pieces=np.kron(U,U.conj())*(dag(U)@z@U).ravel()[None,:]
    G=dag(pieces)@pieces
    G-=dag(dag(P)@pieces)@(dag(P)@pieces)
    xi=np.abs(gaps[:,None]-gaps[None,:])
    weight=np.maximum(1-xi/B,0.)
    errors=[]
    for t in (-.5,0.,.15,2.3):
        def leak(t):
            v=action(H,t*r,z).ravel()
            return norm(v-P@(dag(P)@v))**2
        errors.append(abs(np.sum(G.real*np.cos(xi*t))-(leak(t)+leak(-t))/2))
    # Integrate the actual piecewise constant sliding projection. Only
    # projected coefficients are needed since the raw pieces are orthogonal.
    def window(t):
        v=(dag(P)@pieces)*np.exp(1j*gaps*t)[None,:]
        ends=np.r_[gaps-B,gaps]
        order=ends.argsort()
        widths=np.diff(ends[order])
        swept=np.cumsum(np.column_stack((v,-v))[:,order],axis=1)
        return norm(z)**2-np.dot(widths,np.sum(np.abs(swept[:,:-1])**2,axis=0))/B
    Zs=[]
    for j in range(6):
        x=np.sum(G.real*weight*np.cos(xi*j/B))
        Zs.append(x)
        errors.append(abs(x-(window(j/B)+window(-j/B))/2))
    keep=(xi>0)&(xi<B)
    u=xi[keep]
    order=u.argsort()
    widths=np.diff(np.r_[0.,u[order],B])
    slopes=np.cumsum(np.r_[G.real[xi==0].sum(),G.real[keep][order]])
    errors.append(abs(widths@slopes/B-Zs[0]))
    variation=widths@np.abs(slopes-Zs[0])
    assert max(errors)<2.e-9 and min(Zs)>-1.e-10 and max(Zs)<1.0000000001
    print("orbit beta %.2f alpha %.2f h %.2f B %.1f  Z[0:6]"%(beta,alpha,h,B),
          " ".join("%.7f"%v for v in Zs),"Delta %.7f  max_identity_error %.3g"%(variation,max(errors)))

if __name__=="__main__":
    for beta,alpha,h,t in [(.35,2.05,.21,.81),(1.6,2.25,.58,-1.71),(3.,2.50,1.,2.4)]:
        blocks(beta,alpha,h,t)
        response(beta,alpha,t)
        samples(beta,alpha,h,11.)
    print("All finite identities passed. Fixed nonzero h tested only at n=5.")
