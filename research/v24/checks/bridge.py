"""Isolate the two-cut unitary. Compare three receiver inverse temperatures."""
import sys,csv
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import certificate as C
from certificate import H,np,eigh

def solve(l,s,r,h,b,t,it):
    n=l+s+r
    L,M,D,R=2**l,2**(l+s),2**(s+r),2**r
    S=2**s
    Hfull=H.chain(n,h)[0]
    Fx=H.split(n,h,l)
    Fy=H.split(n,h,l+s)
    Fxy=np.kron(H.split(l+s,h,l),np.eye(R))+np.kron(np.eye(M),H.chain(r,h)[0])
    def exp(A):
        e,U=eigh(A,driver="evd")
        return (U*np.exp(1j*t*e))@U.T
    def rectangle(W,Wx,Wy,Wxy):
        return Wy.conj().T@W@Wx.conj().T@Wxy
    W,Wx,Wy,Wxy=map(exp,[Hfull,Fx,Fy,Fxy])
    V=rectangle(W,Wx,Wy,Wxy)
    I=np.eye(len(W))
    assert H.hs(V@V.conj().T-I)<1.e-8
    assert H.hs(rectangle(Wx,Wx,Wxy,Wxy)-I)<1.e-8
    assert H.hs(rectangle(Wy,Wxy,Wy,Wxy)-I)<1.e-8
    receiver=np.kron(np.eye(M),H.chain(r,h)[0])
    energy=C.maxval(V.conj().T@receiver@V-receiver)
    results=[np.linalg.norm(V-I,2),energy]
    Gs=C.weights(s,h,b,.5)
    for f in (0.,.5,1.):
        Gr=C.weights(r,h,f*b,.5)
        Ginv=C.weights(r,h,f*b,-.5)
        Y=np.kron(np.eye(M),Ginv)@V@np.kron(np.eye(L),np.kron(Gs,Gr))
        J=Y.reshape(M,R,L,D).transpose(3,1,2,0).reshape(D*R,L*M)
        lo,hi=C.test(J,D,R,L,M,it)[:2]
        results.extend([lo,hi,2*np.log(hi)+(1-f)*b*energy])
        if not t:
            assert abs(hi-1)<3.e-6 and abs(lo-1)<3.e-6
    return results

COL=("index l s r h beta t norm energy lo0 hi0 gain0 lo5 hi5 gain5 lo1 hi1 gain1").split()
def run(index,it=36):
    h,b=H.GROUPS[index%20]
    l,s,r=[(1,1,1),(1,2,1),(2,1,2),(1,3,1),(2,2,2)][index//20]
    t=s*(.15,.5,1.,1.75)[(index%20)//5]*(-1)**(index%2)
    key=[index,l,s,r,h,b,t]
    ans=key+solve(*key[1:],it)
    assert len(ans)==len(COL)
    return ans
if __name__=="__main__":
    solve(1,2,1,1.,1.35,0.,20)
    if len(sys.argv)==1:print(run(12,10))
    else:
        for j in range(int(sys.argv[2]),int(sys.argv[3])):
            ans=run(j)
            with (Path(sys.argv[1])/("bridge%03d.csv"%j)).open("x",encoding="utf8",newline="") as f:
                w=csv.writer(f,lineterminator="\n")
                w.writerow(COL)
                w.writerow(ans)
            print(j,ans[11::3],flush=True)
