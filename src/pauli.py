"""Time ordered product from left to right, Hamiltonian plus sign. Reference implementation.
Pauli convention P(x,z)=i^popcount(x&z) X^x Z^z, including Y.
F(j,t) is the complex coefficient f_j(t) in units of its envelope w_j.
A query returns a value in the complex unit disk with mean Tr(Q U)/(a Tr U) for Q != I.
"""
import math,cmath,random
from bisect import bisect_right
from itertools import accumulate
from collections import defaultdict

def anti(p,q):
    return (((p[0]&q[1]).bit_count()+(p[1]&q[0]).bit_count())&1)!=0

def mul(p,q):
    x,z=p;u,v=q
    t=x^u,z^v
    k=(x&z).bit_count()+(u&v).bit_count()+2*(z&u).bit_count()-(t[0]&t[1]).bit_count()
    return t,1j**(k%4)

def parse(word):
    if any(c not in 'IXYZ' for c in word):raise ValueError(word)
    return tuple(sum(1<<j for j,c in enumerate(word) if c in t) for t in ('XY','ZY'))

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

def phi(d):
    return math.expm1(d)/d if d else 1.

class Pick:
    def __init__(self,items,weights):
        self.items=list(items)
        self.cum=list(accumulate(weights[j] for j in self.items))
        self.mass=self.cum[-1] if self.cum else 0
    def draw(self,r):
        return self.items[min(len(self.items)-1,bisect_right(self.cum,r.random()*self.mass))]

def shifted(F,v):
    return lambda j,t:F(j,(t+v)%1)

def poisson(x,rng):
    # Small parameters only.
    if not x:return 0
    p=math.exp(-x);q=rng.random();k=0
    while q>p:
        k+=1;q*=rng.random()
    return k

class Dyson:
    def __init__(self,labels,weights,a,seed=10):
        self.r=random.Random(seed)
        self.P=[parse(p) if isinstance(p,str) else p for p in labels]
        self.w=list(map(float,weights))
        if not (0<a<=1 and len(labels)==len(weights) and min(self.w)>0):raise ValueError('bad envelope')
        self.a=a;neigh=defaultdict(list)
        for j,(x,z) in enumerate(self.P):
            if not x|z:raise ValueError('Remove identity terms')
            for i in bits(x|z):neigh[i].append(j)
        self.all=Pick(range(len(self.P)),self.w)
        self.rows={i:Pick(row,self.w) for i,row in neigh.items()}
        self.L=max(d.mass for d in self.rows.values())
        self.anti=[Pick([k for k,q in enumerate(self.P) if anti(p,q)],self.w) for p in self.P]
        self.D=max(d.mass for d in self.anti)
        self.b=a*self.D
        if len(set(self.P))!=len(self.P):raise ValueError('merge identical labels')
        self.index={P:i for i,P in enumerate(self.P)}
        self.mu=max(self.w)
        self.R=self.L+(1/a-1)*self.mu
        self.upper=self.R*phi(self.b)+self.L*a
        self.child=self.L*phi(self.b)+self.R*(math.exp(self.b)-phi(self.b))+2*self.L*a
        if max(self.upper,self.child)>=1:raise ValueError('outside two scalar tests')
        self.calls=0;self.twist_count=0;self.pairs=0

    def query(self,Q,F):
        """For nonidentity Q. Recursion follows the expectation identity in the paper."""
        self.calls+=1
        mask=Q[0]|Q[1]
        if not mask:raise ValueError('Identity handled analytically')
        i=(mask&-mask).bit_length()-1
        if i not in self.rows:return 0
        row=self.rows[i];rng=self.r;a=self.a
        # First branch uses extra mass for the unique case P_j = Q.
        # All other first-branch children are nonidentity.
        j0=self.index.get(Q)
        R=row.mass+((1/a-1)*self.w[j0] if j0 is not None else 0)
        first=R*phi(self.b)
        branch=rng.random()
        if branch>=first+row.mass*a:return 0
        negative=branch>=first
        j=row.draw(rng) if negative or rng.random()*R<row.mass else j0
        P=self.P[j];b=a*self.anti[j].mass
        if not negative and rng.random()*phi(self.b)>=phi(b):return 0
        s=rng.random()
        def G(k,t):
            return F(k,t)*(s if (self.P[k][0]|self.P[k][1])>>i&1 else 1.)
        if negative:
            self.pairs+=1
            v=rng.random()
            result=-F(j,v)*self.query(Q,G)
            return result*self.query(P,shifted(G,v)) if result else 0
        # Bias the insertion time by exp(2*b*min(v,1-v)).
        u=math.log1p(math.expm1(b)*rng.random())/b if b else rng.random()
        left=rng.random()<.5
        v=u/2 if left else 1-u/2
        q,phase=mul(Q,P) if left else mul(P,Q)
        result=phase*F(j,v)
        def twist(k,t):
            return anti(P,self.P[k]) and (t<v if left else t>v)
        def T(k,t):return G(k,t)*(-1 if twist(k,t) else 1)
        if q!=(0,0):
            result*=self.query(q,T)
            if not result:return 0
        for _ in range(poisson(b*u,rng)):
            self.twist_count+=1
            h=self.anti[j].draw(rng);p=rng.random()
            y=rng.random()*v if left else v+(1-v)*rng.random()
            def mix(k,t,p=p):return G(k,t)*(1-2*p if twist(k,t) else 1)
            result*=-G(h,y)*self.query(self.P[h],shifted(mix,y))
            if not result:return 0
        return result

    def logdraw(self,F):
        r=self.r
        j=self.all.draw(r);v=r.random();s=r.random()
        G=lambda k,t:s*F(k,(t+v)%1)
        return self.a*self.all.mass*F(j,v)*self.query(self.P[j],G)
