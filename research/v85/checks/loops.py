"""Exact integer certificate for the repeated three-block tree.
The root field is used first and never again. In the DP, a and b are
bit masks, j counts field events, k-j counts intrablock bonds.
"""
from collections import defaultdict
from math import factorial,isqrt
def blocks(m,lim,div=1000):
    W=[(1<<i,1<<j,isqrt(div**2//(i-j)**5)) for i in range(m) for j in range(i)]
    words=[1<<i for i in range(m) if i!=m//2]
    f=1<<(m//2)
    a={(f,f,1):1}
    cache={}
    for k in range(1,2*lim):
        if k%2:
            yield k, {(x,y):v for (x,y,j),v in a.items() if j==(k+1)//2}
        if k==2*lim-1:return
        b=defaultdict(int)
        for (x,y,j),v in a.items():
            if (x,y) not in cache:
                cache[x,y]=([x^z for z in words if y&z],[(y^z^w,c) for z,w,c in W if bool(x&z)!=bool(x&w)])
            A,B=cache[x,y]
            if j<lim:
                for z in A:b[z,y,j+1]+=v
            if k-j<lim-1:
                for w,c in B:b[x,w,j]+=v*c
        a=b

def prove():
    m,lim,u,div=8,18,3,1000
    v=defaultdict(int)
    den=factorial(2*lim-1)*div**(lim-1)
    for k,c in blocks(m,lim,div):
        assert k%2
        p=k*u**(k+1)*(den//(factorial(k)*div**(k//2)))
        assert p*factorial(k)*div**(k//2)==k*u**(k+1)*den
        for x,r in c.items():
            v[x]+=p*r
    sq=sum(r*r for r in v.values())
    num=sq**3
    cost=den**6*(2*lim)**12*m**15*63**2*6**5
    assert num*100>211*cost
    print("Exact triple-block growth squared",num/cost,"states",len(v),flush=True)
    print("Squared numerator",sq)
    return num,cost

if __name__=="__main__":
    prove()
