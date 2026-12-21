from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from base import np,norm,dag,store,argparse,chain,unitary,gibbs,I,X,Y,Z,tensor

def polar():
    yield "sites field abs_entry target endpoint_error residual second gap".split()
    for m in (2,3,4,5,6,8,12,16,24,32,48,64,96):
        for h in (.22,.51,.8,.97):
            B=h*np.eye(m)-np.eye(m,k=-1)
            U,s,Vh=np.linalg.svd(B)
            # For a numerically singular B the last sign is ill-conditioned.
            # Compare the magnitude of the singular contribution separately.
            reg=U[0,:-1]@Vh[:-1,-1]
            edge=abs(U[0,-1]*Vh[-1,-1])
            left=h**np.arange(m)
            res=norm(left@B)/norm(left)
            assert s[-2]>=1-h-1e-11 and res<=h**m+1e-14
            assert abs(edge-(1-h*h)/(1-h**(2*m)))<=4*res/(1-h)+1e-10
            yield m,h,edge,1-h*h,abs(reg),res,s[-2],1-h

def order():
    yield "sites field nearest polar long_range mean_square moment moment_error".split()
    for m in range(2,9):
        for h in (.35,.69,.93,1.21):
            ops,bonds,field=chain(m,2.5,h)
            near=sum(A for (i,j),A in bonds.items() if j==i+1)
            full=sum(bonds.values())
            M=sum(a[2] for a in ops)/m
            end=ops[0][2]@ops[-1][2]
            v=np.linalg.eigh(near+sum(field))[1][:,-1]
            nn=np.vdot(v,end@v).real
            U,s,Vh=np.linalg.svd(h*np.eye(m)-np.eye(m,k=-1))
            polar=abs((U@Vh)[0,-1])
            assert abs(nn-polar)<1e-9
            E,W=np.linalg.eigh(full+sum(field))
            psi=W[:,-1]
            lr=np.vdot(psi,end@psi).real
            assert lr>=nn-1e-9
            freq=E[-1]-E
            mass=abs(dag(W)@M@psi)**2
            moment=mass@freq
            error=abs(moment-2*np.vdot(psi,sum(field)@psi).real/m**2)
            assert error<1e-10 and moment<=2*h/m+1e-10
            yield m,h,nn,polar,lr,sum(mass),moment,error

def windows():
    yield "sites field width frequency norm_squared top_state lower_bound".split()
    for m in range(3,8):
        for h in (.43,.82,1.34):
            ops,bonds,field=chain(m,2.5,h)
            H=sum(bonds.values())+sum(field)
            E,U=np.linalg.eigh(H)
            M=dag(U)@(sum(a[2] for a in ops)/m)@U
            mass=abs(M[:,-1])**2
            gap=E[:,None]-E
            for T in (.3,1.,4.,12.):
                for x in (-.8,0.,.2,1.):
                    A=M*np.exp(-.5*(T*(x+gap))**2)
                    b=norm(A,2)**2
                    top=norm(A[:,-1])**2
                    low=sum(mass)*np.exp(-(x*T)**2)-T*(mass@(E[-1]-E))
                    assert b+1e-10>=top>=low-1e-10
                    yield m,h,T,x,b,top,low

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    a=q.parse_args()
    store("polar",polar(),a.save)
    store("order",order(),a.save)
    store("windows",windows(),a.save)
