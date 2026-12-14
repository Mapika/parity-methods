"""Generate bounded-arity encodings, repair their rank, and check recovery.
Finite simulations do not certify the asymptotic annulus property.
"""
from math import log,exp,log1p
from random import Random
from time import perf_counter
from recover import Linear,recover,marginal_fields
from recovery_masks import build
from tables import save
from collections import Counter

def constants():
    h=lambda x:-x*log(x)-(1-x)*log(1-x)
    cap=2*exp(-22+.86)
    low=2*exp(-22-.86)/(1+exp(-22)+2*exp(-22-.86))
    assert cap<1.319e-9 and low>2e-10
    u=3.025
    k=1+u+(5-u)*log(u)+(4-u)*log(.0015)
    flow=h(.00075)+.000515*log(cap)-log1p(-cap)
    dense=3*h(.01)+log(2*exp(.86)*(exp(-11)+exp(-22)))
    assert k<-.128 and flow<-.00438
    assert 3*h(.01)-25/72<-.179 and (dense+6*h(.01))/3< -2.98
    return dict(expansion_exponent=k,sparse_flow_rate=flow,dense_move_rate=(dense+6*h(.01))/3)

def sparse_basis(n,rng):
    a=[0]*n
    for _ in range(5):
        p=list(range(n));rng.shuffle(p)
        for i,j in enumerate(p):a[i]^=1<<j
    H=Linear();lost=[]
    for j,row in enumerate(a):
        if not H.insert(row):lost.append(j)
    unused=[i for i in range(n) if i not in H.pivots]
    assert len(unused)==len(lost)
    for i,j in zip(lost,unused):
        a[i]=1<<j
        assert H.insert(a[i])
    assert len(H.pivots)==n
    assert max(map(int.bit_count,a))<=5
    cols=Counter()
    for x in a:
        while x:
            t=x&-x;cols[t]+=1;x^=t
    assert max(cols.values())<=6
    return a,len(lost)

def test(side,seed):
    n=side**2;rng=Random(seed+905)
    e,j,nb,t,h,d,u,pp,pm=build(side,seed)
    C,replaced=sparse_basis(n,rng)
    xx=[1<<i for i in range(n)]
    aa=[row<<n for row in C];bb=[1<<(i+2*n) for i in range(n)]
    items=[]
    for i in range(n):
        x,a,b=xx[i],aa[i],bb[i]
        items.extend([(x,h[i]),(x^a,d[i]),(a,5.5),(b,5.5),(a^b,5.5)])
    items.extend((xx[i]^xx[l],v) for (i,l),v in zip(e,j))
    rng.shuffle(items);start=perf_counter()
    groups,edges=recover(items,n)
    out=marginal_fields(groups,dict(items));elapsed=perf_counter()-start
    assert set(out)==set(xx)
    assert all(groups[x][0]==a for x,a in zip(xx,aa))
    assert all(edges[frozenset((xx[i],xx[l]))]==v for (i,l),v in zip(e,j))
    err=max(abs(out[x]-u[i]) for i,x in enumerate(xx));assert err<1e-12
    return dict(side=side,seed=seed,spins=3*n,arity=max(x.bit_count() for x,w in items),rows_replaced=replaced,max_error=err,seconds=elapsed)
if __name__=='__main__':
    print(constants())
    rows=[test(s,z) for s in (8,16,24,32) for z in (809,811,813)]
    save('sparse_recovery',rows)
    print(max(r['max_error'] for r in rows),max(r['seconds'] for r in rows))
