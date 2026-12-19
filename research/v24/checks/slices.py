"""Check the comparison of two cut moments with ordinary entropy transport.

The right-hand unitary on the purifying index cancels on each arc. Include
it at the branch point, where the orthogonal projection sees both indices.
"""
import sys,time,csv
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import history as H
import numpy as np
from scipy.linalg import eigh,eigvalsh

class Ref:
    def __init__(self,n,j,h,beta):
        self.left=1<<j
        self.right=1<<(n-j)
        e,U=eigh(H.chain(n-j,h)[0],driver="evd")
        w=-beta*(e-e[0])
        self.w=w-np.log(np.exp(w).sum())
        self.U=U
        self.log=(U*self.w)@U.T
    def row(self,X):
        return X.reshape(self.left,self.right,-1).transpose(1,0,2).reshape(self.right,-1)
    def undo(self,B):
        return B.reshape(self.right,self.left,-1).transpose(1,0,2).reshape(self.left*self.right,-1)
    def density(self,X):
        B=self.row(X)
        return B@B.conj().T
    def entropy(self,rho):
        e=eigvalsh(rho,driver="evd")
        assert abs(e.sum()-1.)<3.e-8 and e[0]>-1.e-10
        a=e[e>0.]
        return a@np.log(a)-H.pairing(rho,self.log)
    def thermal(self,rho,q,features=False):
        p=1/(1-2*q)
        G=(self.U*np.exp(-q*self.w))@self.U.T
        A=G@rho@G
        if features:
            w,U=eigh(A,driver="evd")
        else:
            w=eigvalsh(A,driver="evd")
        assert w[0]>-1.e-9*w[-1]
        w=np.maximum(w,0.)
        den=(w**p).sum()
        F=np.log(den)/(2*p*q)
        if features:
            # The power p on the weighted row singular values gives
            # (BB*)^((p-1)/2) B on the unpowered row B.
            K=(U*(w**((p-1)/2)/np.sqrt(den)))@U.conj().T@G
            W=(U*(w**p/den))@U.conj().T
            assert H.hs(K@rho@K.conj().T-W)<2.e-8
            return F,K,W
        return F

FIELDS="n h beta kind side index piece start t mass q Fx Fy Dx Dy DC0 DC1 Cy gain delta err tilt overlap".split()
QVAL=(.0625,.03125,.015625,.0078125,.00390625)
def examine(S,refs,par,X,x,t,piece,weights):
    M=H.hs(X)**2
    assert M>1.e-22
    X=X/np.sqrt(M)
    L,R=refs[x],refs[x+1]
    WX=L.row(X)
    W=WX@WX.conj().T
    P=S.prop(t)
    Y=P@X
    C=R.density(Y)
    Dx=L.entropy(W)
    Dy=R.entropy(C)
    for q in weights:
        Fx,K,Z=L.thermal(W,q,True)
        Fy=R.thermal(C,q)
        assert Fx+1.e-7>Dx and Fy+1.e-7>Dy
        A=L.undo(K@WX)
        overlap=abs(np.vdot(A,X))**2
        assert overlap<1+3.e-8
        DC0=L.entropy(Z)
        DC1=R.entropy(R.density(P@A))
        Cy=R.entropy(H.marginal(Z,2))
        gain=Fy-Fx
        delta=DC1-DC0
        yield [*par,piece,x,t,M,q,Fx,Fy,Dx,Dy,DC0,DC1,Cy,gain,delta,gain-delta,delta-(Dy-Dx),overlap]

def trial(index,folder=None,weights=QVAL,short=False):
    tic=time.monotonic()
    n,h,b=H.GRID[index]
    S=H.Study(n,h,b)
    refs={j:Ref(n,j,h,b) for j in (3,4,5)}
    # Rotate the input families across the lattice of (size,field,beta).
    kinds=H.KINDS+["raise*","probe*"]
    allk=kinds if n<=9 else [kinds[(index+3*j)%7] for j in range(3)]
    if short:assert "raise*" in allk
    print("starting",index,n,h,b,round(time.monotonic()-tic,2),flush=True)
    allrows=[]
    for j,key in enumerate(allk):
        if short and key!="raise*":continue
        kind=key.strip("*")
        side=int(key.endswith("*"))
        X=S.initial(kind)
        if side:X=X.conj().T
        par=[n,h,b,kind,side,index]
        t=(.125,.35,.9,1.75)[(index+j)%4]*(-1 if (index+2*j)%3==1 else 1)
        U=S.rotate(X,t)
        V=S.cuts[4].project(U)
        assert abs(H.hs(V)**2+H.hs(U-V)**2-1.)<2.e-8
        for Y,x,dt,slot in ((X,3,t,"first"),(V,4,t,"kept"),(U-V,4,t,"rejected")):
            rows=list(examine(S,refs,par,Y,x,dt,slot,weights))
            assert all(len(a)==len(FIELDS) for a in rows)
            allrows+=rows
        print(key,len(allrows),round(time.monotonic()-tic,2),flush=True)
    if folder:
        with (Path(folder)/("slice%03d.csv"%index)).open("x",encoding="utf8",newline="") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(FIELDS)
            w.writerows(allrows)
    S.prop.cache_clear()
    H.chain.cache_clear()
    return allrows

if __name__=="__main__":
    if len(sys.argv)==1:
        a=trial(11,None,short=True)
        print("max absolute remainder",max(abs(line[-3]) for line in a))
    elif sys.argv[1]=="probe":
        trial(int(sys.argv[2]),None,short=True)
    else:
        for index in range(int(sys.argv[2]),int(sys.argv[3])):
            trial(index,sys.argv[1])
