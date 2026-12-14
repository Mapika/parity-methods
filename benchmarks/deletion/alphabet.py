"""Independent finite tests for integer systems and small cyclic alphabets.
No assumption that a nonzero multiple preserves a column's support."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
from math import prod
from collections import defaultdict

def coefficients(A,w,K,mod=0,all_symbols=False):
    m=len(A);n=len(A[0])
    def add(a,b):return tuple((x+y)%mod if mod else x+y for x,y in zip(a,b))
    zero=(0,)*n
    terms=[[tuple(x*t%mod if mod else x*t for x in a)
            for t in (range(1,mod)if all_symbols else (1,))]for a in A]
    @lru_cache(None)
    def inverse(i):
        # Sparse convolution of the formal inverses for one active row.
        D={(zero,0):1}
        for j in range(m):
            if not A[j][i]:continue
            R=defaultdict(int,D)
            for k in range(1,K+1):
                for b in [b for b,d in R if d==k-1]:
                    for a in terms[j]:
                        R[add(a,b),k]-=R[b,k-1]*w[j]
            D=R
        return [(b,h,-x)for (b,h),x in D.items()if x and h]
    @lru_cache(None)
    def M(b,k):
        if b==zero:return int(k==0)
        if k==0:return 0
        i=next(i for i,t in enumerate(b)if t)
        return sum(c*M(add(b,v),k-h)for v,h,c in inverse(i)if h<=k)
    out=[0]*(K+1)
    for j in range(m):
        d={zero:1}
        for k in range(1,K+1):
            t=defaultdict(int)
            for a in terms[j]:
                for b,c in d.items():t[add(a,b)]+=c*w[j]
            d=t
            for u in range(k,K+1):
                out[u]+=(-1)**(k+1)*sum(c*M(v,u-k)for v,c in d.items())
    return out

def test():
    g=Random(13981);K=6
    for mod,full in [(0,False),(6,False)]+[(s,True)for s in (2,3,4,5,6,8)]:
        for i in range(12):
            m=4;n=3
            A=[tuple(g.randrange(mod) if mod else g.randrange(-2,3)for p in range(n))for j in range(m)]
            if mod in [4,6,8]and full:A[0]=(mod//2,1,0);A[1]=(mod//2,0,0)
            if i==0:A[3]=(0,0,0)
            w=[F(g.choice([-6,-5,2,3,4,7]),11)for j in range(m)]
            W=[0]*(K+1);ref=W.copy()
            for word in product(range(mod if full else 2),repeat=m):
                z=[sum(u*a[l]for a,u in zip(A,word))for l in range(n)]
                if any(v%mod if mod else v for v in z):continue
                idx=[j for j in range(m)if word[j]]
                W[len(idx)]+=prod(w[j]for j in idx)
            for k in range(1,K+1):ref[k]=k*W[k]-sum(W[j]*ref[k-j] for j in range(1,k))
            assert ref==coefficients(A,w,K,mod,full)
        print('modulus',mod,'full alphabet',full,'12 exhaustive coefficient checks passed')
if __name__=='__main__':test()
