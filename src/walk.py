"""Parity queries on a binary factor graph.

A set is an integer mask. A sign configuration z stores -1 at each set bit.
The unnormalized log density is sum(J[A] * chi_A(z)), including J[0].
All stochastic routines use random.Random. Exactness statements are about the
real-arithmetic algorithms. This reference implementation uses binary64.
"""
from collections import defaultdict
from bisect import bisect_right
from itertools import accumulate
from math import tan, tanh, pi, log, exp, log1p
import numpy as np

def bits(x):
    if x<0:raise ValueError('Masks must be nonnegative')
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def sign(x):
    return 1-2*(x.bit_count()&1)

def walsh(x):
    x=np.array(x,copy=True,dtype=np.result_type(np.asarray(x),float))
    assert x.ndim==1 and len(x)>0 and (len(x)&(len(x)-1))==0
    k=1
    while k<len(x):
        a=x.reshape(-1,2*k)
        b=a[:,:k].copy()
        a[:,:k]+=a[:,k:]
        a[:,k:]=b-a[:,k:]
        k*=2
    return x

def expand(index,scope):
    return sum(1<<int(scope[j]) for j in bits(index))

def add_factor(J,scope,table):
    """Add the logarithm of a positive factor. First variable varies fastest."""
    assert len(set(scope))==len(scope) and len(table)==(1<<len(scope))
    for j,w in enumerate(walsh(table)/len(table)):
        m=expand(j,scope)
        J[m]=J.get(m,0.)+w

def pin(J,mask,minus):
    out=defaultdict(float)
    for a,c in J.items(): out[a&~mask]+=c*sign(a&mask&minus)
    return {a:c for a,c in out.items() if c!=0}

def exact(J,n):
    if n>22: raise ValueError('This test oracle enumerates states.')
    j=np.zeros(1<<n,dtype=complex)
    for a,c in J.items(): j[a]=c
    y=walsh(j)
    w=np.exp(y-y.real.max())
    m=walsh(w)/len(w)
    return np.log(m[0])+y.real.max(),m/m[0]

class Choices:
    def __init__(self,items):
        items=list(items)
        self.items=[(a,w/abs(w)) for a,w in items if w!=0]
        self.cum=list(accumulate(abs(w) for a,w in items if w!=0))
        self.mass=self.cum[-1] if self.cum else 0.
    def draw(self,rng):
        if not self.mass: raise ValueError('Empty distribution')
        return self.items[min(len(self.items)-1,bisect_right(self.cum,rng.random()*self.mass))]

def odd_degree(x,rng):
    """Return k with mass [z^k]tan(z) * x^k for k odd, zero on leftover.
    The recursion uses tan' = 1 + tan^2. No preset truncation.
    """
    if not 0<=x<=pi/4+5e-14: raise ValueError('Outside the series envelope')
    u=rng.random()
    if u>=tan(x): return 0
    if u<x: return 1
    s=x; weights=[x]
    for j in range(1,1000):
        w=x*sum(weights[i]*weights[j-i-1] for i in range(j))/(2*j+1)
        if w==0: break
        s+=w
        if u<s: return 2*j+1
        weights.append(w)
    raise ArithmeticError('Unresolved CDF, use higher precision')

class Model:
    def __init__(self,J,n):
        self.J={int(a):w for a,w in J.items() if w!=0}
        self.n=n
        if any(a<0 or a>>n for a in self.J): raise ValueError('Out of range mask')
        self.rows=[[] for _ in range(n)]
        for a,w in self.J.items():
            for i in bits(a): self.rows[i].append((a,w))
        self.choices=[Choices(row) for row in self.rows]
        self.L=max([row.mass for row in self.choices]+[0.])
        self.squares=[sum(abs(w)**2 for _,w in row) for row in self.rows]
        self.real=all(np.imag(w)==0 for w in self.J.values())
        self.activ=Choices([(a,w) for a,w in self.J.items() if a])
        self.cache={}
    def table(self,i):
        """Map of parity toggles to exact-in-real-arithmetic Walsh coefficients.
        Cost exponential only in incident term count. A toggle includes i.
        """
        if i not in self.cache:
            inc=self.rows[i]
            k=len(inc)
            if k>18: raise ValueError('Use the series method for large incidence')
            s=np.zeros(1<<k,complex)
            for j,(_,w) in enumerate(inc):s[1<<j]=w
            h=np.tanh(walsh(s))
            coeff=walsh(h)/len(s)
            out=defaultdict(complex)
            for mask,w in enumerate(coeff):
                if mask.bit_count()%2==0:continue
                a=0
                for j in bits(mask): a^=inc[j][0]
                out[a]+=w
            out={a:w for a,w in out.items() if w}
            self.cache[i]=(out,Choices(list(out.items())))
        return self.cache[i]
    def norm(self):
        return max(self.table(i)[1].mass for i in range(self.n))
    def pivot(self,S,policy):
        if policy=='first':return (S&-S).bit_length()-1
        if policy=='light':return min(bits(S),key=lambda j:self.choices[j].mass)
        raise ValueError(policy)
    def walk(self,S,rng,t=1.,method='series',fixed=0,minus=0,policy='first'):
        if S>>self.n:raise ValueError('Query mask exceeds n')
        if not 0<=t<=1:raise ValueError('Scale must be in [0,1]')
        if method=='series' and t*self.L>=pi/4:
            raise ValueError('Use cancellation for real endpoint queries or logdraw for complex log Z')
        if method=='cancel' and (not self.real or t*self.L>pi/4+5.e-14):
            raise ValueError('Cancellation requires real weights within the bound')
        if method=='table' and not self.real and self.L>pi/4:
            raise ValueError('No certified complex moments')
        phase=sign(S&fixed&minus)
        S&=~fixed
        steps=terms=0
        while S:
            i=self.pivot(S,policy); steps+=1
            if method=='table':
                if t!=1: raise ValueError('Use series for temperature scaling')
                row=self.table(i)[1]
                if row.mass>=1: raise ValueError('Table is not contractive')
                if rng.random()>=row.mass:return 0,steps,terms
                toggle,sg=row.draw(rng); phase*=sg; terms+=1
            elif method in ('series','cancel'):
                if method=='cancel' and not self.real:raise ValueError('Cancellation requires real weights')
                row=self.choices[i]
                k=odd_degree(row.mass*t,rng)
                if not k:return 0,steps,terms
                phase*=(-1)**((k-1)//2); toggle=0
                triple=[] if k==3 and method=='cancel' else None
                for _ in range(k):
                    a,sg=row.draw(rng); toggle^=a;phase*=sg
                    if triple is not None:triple.append(a)
                terms+=k
                if method=='cancel':
                    if k==1 and rng.random()<t*t*(self.squares[i]-2*abs(self.J[a])**2/3):
                        return 0,steps,terms
                    if k==3 and len(set(triple))<3:
                        return 0,steps,terms
            else:raise ValueError(method)
            phase*=sign(toggle&fixed&minus)
            S^=toggle&~fixed
        return phase,steps,terms
    def draw(self,rng,sites=None,method='table',fixed=0,minus=0):
        if not self.real:raise ValueError('Sampling requires real weights')
        if method=='table' and self.norm()>=1:raise ValueError('No strict table certificate')
        if method=='series' and self.L>=pi/4:raise ValueError('Use table method at boundary')
        if method=='cancel' and self.L>pi/4+5.e-14:raise ValueError('Outside series envelope')
        if sites is None: sites=range(self.n)
        minus&=fixed
        cost=0
        for i in sites:
            if fixed>>i&1:continue
            val,steps,_=self.walk(1<<i,rng,method=method,fixed=fixed,minus=minus)
            cost+=steps
            if val.real<0 or (val==0 and rng.random()<.5):minus|=1<<i
            fixed|=1<<i
        return minus,cost
    def truncate(self,S,tol=1.e-9,depth=200,cap=20000,fixed=0,minus=0):
        """Floating point evaluation of a deterministic residual certificate.
        At the cap discard smallest terms and charge their l1 norm to the bound.
        The model must be real or have normalized parity moduli at most 1.
        """
        if not self.real and self.L>pi/4:
            raise ValueError('No modulus guarantee')
        frontier={S&~fixed:sign(S&minus&fixed)}
        total=frontier.pop(0,0); loss=0.; visits=0
        rad=sum(abs(w) for w in frontier.values())
        best=total,rad,0
        for step in range(1,depth+1):
            if rad<=tol or not frontier: break
            nxt=defaultdict(complex)
            for mask,weight in frontier.items():
                i=self.pivot(mask,'first')
                visits+=1
                for a,w in self.table(i)[0].items():
                    nxt[mask^(a&~fixed)]+=weight*w*sign(a&fixed&minus)
            total+=nxt.pop(0,0)
            if len(nxt)>cap:
                pairs=sorted(nxt.items(),key=lambda z:-abs(z[1]))
                loss+=sum(abs(w) for a,w in pairs[cap:])
                nxt=dict(pairs[:cap])
            frontier=nxt
            rad=loss+sum(abs(w) for w in frontier.values())
            if rad<best[1]:best=total,rad,step
        return (*best,visits)
    def logdraw(self,rng):
        """One unbiased, finite second-moment draw of the continued log Z."""
        if self.L>pi/4+5.e-14:raise ValueError('Outside zero-free bound')
        base=self.J.get(0,0.)
        if not self.activ.mass:return base,0
        a,sg=self.activ.draw(rng)
        u=1-rng.random()
        t=1-u**(2/3)
        v,steps,_=self.walk(a,rng,t=t)
        return base+sg*self.activ.mass*v*(2/3)/u**(1/3),steps

class NoisyOR:
    """s=+1 means inactive. Hidden prior may contain a sparse log potential.
    Findings are (leak probability, {site:failure probability}, is_positive).
    External fields are kept separate for strongly biased priors.
    """
    def __init__(self,priors,findings,extra=None):
        if not all(0<p<1 for p in priors):raise ValueError('Priors must be interior')
        self.n=len(priors); h=.5*np.log((1-np.asarray(priors))/np.asarray(priors))
        self.edges=[[] for _ in range(self.n)]
        self.pos=[]; self.findings=findings;self.priors=priors;self.extra=extra or {}
        for leak,parents,pos in findings:
            if not 0<leak<1 or any(not 0<x<1 for x in parents.values()):raise ValueError('Interior parameters needed')
            if not pos:
                for i,r in parents.items():h[i]-=log(r)/2
                continue
            idx=len(self.pos)
            self.pos.append((1-leak,parents))
            for i,r in parents.items():
                w=.5*log((1-(1-leak)*r)/leak)
                self.edges[i].append((('or',idx),w))
        for a,w in self.extra.items():
            if a.bit_count()==1:h[a.bit_length()-1]+=w
            elif a:
                for i in bits(a):self.edges[i].append((('term',a),w))
        self.h=h
        self.rows=[Choices(e) for e in self.edges]
        self.b=max(r.mass for r in self.rows)
        if self.b>=pi/4 or tan(self.b)>=1/3: raise ValueError('Field-independent bound failed')
    def term(self,i,rng):
        (kind,idx),sg=self.rows[i].draw(rng)
        if kind=='term':return idx,sg
        q,parents=self.pos[idx]
        r=parents[i]
        # Choose u with density proportional to 1/(1-u) on [q*r,q].
        # Then k>=1 is geometric with parameter 1-u. Marginal mass is
        # proportional to q^k (1-r^k)/k.
        u=1-(1-q*r)*exp(-rng.random()*log((1-q*r)/(1-q)))
        if not 0<u<1:raise ArithmeticError('Increase precision for extreme leaks')
        k=1+int(log(1-rng.random())/log(u))
        tog=1<<i
        for j,s in parents.items():
            if i!=j and rng.random()<.5*(1-s**k):tog|=1<<j
        return tog,-1
    def correction(self,i,rng):
        """Draw a normalized term of (1-a^2)tanh(v)/(1+a tanh(v))."""
        a=tanh(self.h[i]);row=self.rows[i]
        x=tan(row.mass)
        phase=1;delta=0
        while True:
            # Positive odd degree conditioned on not being killed.
            u=rng.random()*x
            s=row.mass;ws=[s];j=0
            while u>=s:
                j+=1
                w=row.mass*sum(ws[h]*ws[j-h-1] for h in range(j))/(2*j+1)
                if w==0:raise ArithmeticError('Increase precision')
                ws.append(w);s+=w
            phase*=(-1)**j
            for _ in range(2*j+1):
                mask,sg=self.term(i,rng)
                delta^=mask^(1<<i);phase*=sg
            if rng.random()>=abs(a)*x:break
            phase*=(-1 if a>0 else 1)
        return delta,phase
    def walk(self,S,rng,fixed=0,minus=0):
        if S>>self.n:raise ValueError('Query mask exceeds n')
        phase=sign(S&fixed&minus);S&=~fixed
        steps=0
        while S:
            steps+=1
            i=(S&-S).bit_length()-1
            a=tanh(self.h[i]);x=tan(self.rows[i].mass)
            prob=(1-a*a)*x/(1-abs(a)*x)
            u=rng.random()
            S^=1<<i
            if u<abs(a):phase*=(1 if a>0 else -1)
            elif u<abs(a)+prob:
                delta,sg=self.correction(i,rng)
                phase*=sg*sign(delta&fixed&minus);S^=delta&~fixed
            else:return 0,steps
        return phase,steps
    def relative(self,i,rng,fixed=0,minus=0):
        """Unbiased ratio P(active | evidence, pins)/P_base(active)."""
        if fixed>>i&1:raise ValueError('Site already pinned')
        a=tanh(self.h[i]);x=tan(self.rows[i].mass)
        if not x:return 1.,0
        delta,sg=self.correction(i,rng)
        val,steps=self.walk(delta,rng,fixed,minus)
        return 1-(1+a)*x*sg*val/(1-abs(a)*x),steps+1
    def polynomial(self):
        """Small test oracle. Expands positive findings explicitly."""
        J=dict(self.extra)
        for i,p in enumerate(self.priors):add_factor(J,[i],np.log([1-p,p]))
        for leak,parents,pos in self.findings:
            scope=list(parents)
            if len(scope)>18:raise ValueError('Enumeration only for small findings')
            a=np.arange(1<<len(scope));l=np.full(len(a),log1p(-leak))
            for j,r in enumerate(parents.values()):l+=((a>>j)&1)*log(r)
            add_factor(J,scope,np.log(-np.expm1(l)) if pos else l)
        return J
