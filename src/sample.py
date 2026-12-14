"""End-to-end sampler for the exact promised factor family in Slow local dynamics in recoverable coordinates.
Inputs are a list of (binary mask, coefficient) pairs and the number N of hidden sites.
Draws are integer masks in the original coordinates. Set bits encode negative signs.
"""
from random import Random
from math import exp,ceil,log,tanh
from itertools import product
from bisect import bisect_left
from itertools import accumulate
from recover import recover,Linear,marginal_fields,random_basis,require
from rankmix import perfect
from walk import Model,sign,walsh
import numpy as np

class Sampler:
    def __init__(self,items,n,seed=219):
        items=list(items)
        groups,edges=recover(items,n)
        self.n=n;self.rng=Random(seed);C=dict(items)
        field=marginal_fields(groups,C)
        self.x=sorted(groups);index={x:i for i,x in enumerate(self.x)}
        self.h=[field[x] for x in self.x]
        self.nb=[[] for _ in self.x]
        terms={1<<i:h for i,h in enumerate(self.h)}
        for e,w in edges.items():
            i,j=sorted(index[k] for k in e)
            terms[(1<<i)|(1<<j)]=w
            self.nb[i].append((j,w));self.nb[j].append((i,w))
        self.model=Model(terms,n)
        self.rho=max(sum(tanh(abs(w)) for _,w in row) for row in self.nb)
        require(self.rho<1)
        self.pair=[]
        hidden=Linear()
        for i,x in enumerate(self.x):
            a,b,c=groups[x]
            for j,label in enumerate((x,a,b)):require(hidden.insert(label,1<<(i+j*n)))
            def law(s):
                weights=[exp(C[a]*p+C[b]*q+C[c]*p*q+C[x^a]*s*p) for p,q in product((1,-1),repeat=2)]
                return list(accumulate(weights))
            self.pair.append((law(1),law(-1)))
        self.inverse=[]
        for i in range(3*n):
            residual,mask=hidden.normal(1<<i)
            require(not residual)
            self.inverse.append(mask)
    def draw(self,epsilon=None):
        """None invokes the exact rank algorithm in ideal arithmetic. A positive
        tolerance invokes a predetermined number of random-scan heat-bath steps.
        Returns (raw bitmask, number of reduced updates or backward records).
        """
        n=self.n;rng=self.rng
        if epsilon is None:
            require(self.model.norm()<1)
            state,count=perfect(n,[self.model.table(i)[1] for i in range(n)],rng)
        else:
            require(0<epsilon<1)
            state=0;count=ceil(n*log(n/epsilon)/(1-self.rho))
            for _ in range(count):
                i=rng.randrange(n)
                f=self.h[i]+sum(w*sign(state&(1<<j)) for j,w in self.nb[i])
                state&=~(1<<i)
                if rng.random()<1/(1+exp(2*f)):state|=1<<i
        for i in range(n):
            dist=self.pair[i][(state>>i)&1]
            v=bisect_left(dist,rng.random()*dist[-1])
            state|=(v>>1)<<(i+n)
            state|=(v&1)<<(i+2*n)
        return sum(((state&m).bit_count()&1)<<j for j,m in enumerate(self.inverse)),count

def smoke():
    # A two-site randomized encoding. The exact law is independently enumerated.
    basis=random_basis(6,Random(311));terms=[]
    for i in range(2):
        x,a,b=basis[i::2]
        terms.extend([(x,.10*(-1)**i),(x^a,.43),(a,5.5),(b,5.5),(a^b,5.5)])
    terms.append((basis[0]^basis[1],.063))
    c=np.zeros(64)
    for s,w in terms:c[s]=w
    law=np.exp(walsh(c));law/=law.sum()
    sampler=Sampler(terms,2)
    for eps in (None,.001):
        z=[sampler.draw(eps)[0] for _ in range(12000)]
        tv=.5*abs(np.bincount(z,minlength=64)/len(z)-law).sum()
        assert tv<.025
        print('Two-site empirical TV',eps,tv)
if __name__=='__main__':smoke()
