"""Integer boxes: independent degree-by-degree enumeration versus row cancellation.
A None cap means infinity. Each zero column is deliberately retained.
"""
from functools import lru_cache
from fractions import Fraction as F
from random import Random

def compute(A,w,h,K):
    zero=(0,)*len(A[0])
    def add(b,j,d):
        return tuple(v+d*a for v,a in zip(b,A[j]))
    @lru_cache(None)
    def inverse(i):
        D={(zero,0):1}
        for j,a in enumerate(A):
            if not a[i]:continue
            R={}
            p=h[j]+1 if h[j] is not None else K+1
            for (b,d),c in D.items():
                for s in range(K-d+1):
                    sign=(s%p==0)-(s%p==1)
                    if sign:
                        t=(add(b,j,s),d+s)
                        R[t]=R.get(t,0)+sign*c*w[j]**s
            D=R
        return [(b,d,-c) for (b,d),c in D.items() if c and d]
    @lru_cache(None)
    def moment(b,k):
        if b==zero:return int(k==0)
        if k==0:return 0
        i=next(i for i,v in enumerate(b) if v)
        return sum(c*moment(tuple(x+y for x,y in zip(b,a)),k-d)
                   for a,d,c in inverse(i) if d<=k)
    out=[0]*(K+1)
    for j in range(len(A)):
        p=h[j]+1 if h[j] is not None else K+1
        for d in range(1,K+1):
            c=(1-p if d%p==0 else 1)*w[j]**d
            for k in range(d,K+1):
                out[k]+=c*moment(add(zero,j,d),k-d)
    return out

def enumerate_degrees(A,w,h,K):
    v=[0]*(K+1)
    def rec(j,m,x):
        if j==len(A):
            if not any(sum(b*t for b,t in zip(row,x))for row in zip(*A)):
                v[sum(x)]+=m
            return
        k=K-sum(x)
        for t in range(1+(k if h[j] is None else min(k,h[j]))):
            rec(j+1,m*w[j]**t,x+[t])
    rec(0,1,[])
    D=[0]*(K+1)
    for k in range(1,K+1):
        D[k]=k*v[k]-sum(v[j]*D[k-j] for j in range(1,k))
    return D

if __name__=='__main__':
    rng=Random(87)
    for i in range(60):
        A=[(1,1),(-1,-1),(0,0)]+[tuple(rng.randint(-1,1) for _ in range(2)) for _ in range(2)]
        w=[F(rng.choice([-3,-2,1,4]),23) for _ in A]
        h=[rng.choice([1,2,4,8,2**1024,None]) for _ in A]
        h[i%5]=None if i%2 else 2**1024
        assert compute(A,w,h,7)==enumerate_degrees(A,w,h,7)
    print('60 integer-box tests through degree 7 agree, including infinite and 1025-bit caps')
