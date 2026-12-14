"""Rational enclosures throughout. Run with python3 (without -O)."""
from fractions import Fraction as F
from math import factorial

# Round outwards to keep the size of intermediate results under control.
grid = 1 << 180
def down(a):
    return F((a*grid)//1,grid)
def up(a):
    return -down(-a)

def logunit(q):
    assert 1 <= q <= 2
    z = (q-1)/(q+1)
    s = 2*sum(z**i/i for i in range(1,61,2))
    return down(s),up(s+2*z**61/(61*(1-z*z)))

def ln(x):
    x=F(x)
    assert x>0
    k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    a,b=logunit(x)
    c,d=logunit(F(2))
    return a+min(k*c,k*d), b+max(k*c,k*d)

def exp(x):
    x=F(x)
    if x<0:
        l,h=exp(-x)
        return down(1/h),up(1/l)
    k=0
    while x>1: x/=2; k+=1
    t=sum(x**j/factorial(j) for j in range(31))
    l,h=down(t),up(t+F(2,factorial(31)))
    for _ in range(k):
        l,h=down(l*l),up(h*h)
    return l,h

def Hupper(x):
    x=F(x)
    return -x*ln(x)[0]-(1-x)*ln(1-x)[0]

# The alternating series for arctan and Machin's identity.
def atanlo(x,n):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
pi0=F('3.14159')
assert 16*atanlo(F(1,5),10)-4*atanlo(F(1,239),5)>pi0
for r,xmin,q in [(5,'0.1989','.048'),(6,'0.15834','.060')]:
    x=pi0/(4*r-4)
    assert x+x**3/3+2*x**5/15>F(xmin)>F('.0095')/F(q)
# Sampling and circuit example.
j,jp=ln(F(3,2)); k,kp=ln(F(33,32))
assert jp+3*kp<F('.5') and j-3*kp>F('.31')
assert exp('.62')[0]>F(3,2)   # 5 tanh(.31) > 1

# Pauli moments and expected number of children.
E,F0=exp('0.25')
phi=4*(F0-1)
psi=4-3*E
S=5*phi/6
C=phi/3+5*psi/6+F(4,9)
assert max(C,S)<F('.947') and 1/(1-C)<20
print('Pauli S, C upper bounds (displays rounded):',float(S),float(C))

# Sparse hidden parities.
N=4_000_000
u=F('3.025')
bracket=1+u+(5-u)*ln(u)[1]+(4-u)*ln('.0015')[1]
assert bracket<F('-.128')
assert N*exp(-256)[1]+F(N+1,2**40)<F('4e-6')
assert F(1,N)<F('.000005')
pstar=F('2e-10')
eta_lo=2*exp(-22)[0]/(1+exp(-22)[1])
z=eta_lo*exp('-.86')[0]
assert z/(1+z)>pstar
ql,q=exp('-21.14')
ql*=2; q*=2
assert q<F('1.319e-9')
flow=Hupper('.00075')+F('.000515')*ln(q)[1]-ln(1-q)[0]
assert flow<F('-.00438')
assert exp(-F('.00138')*N)[1]<pstar*ql/4
print('Sparse expansion, traffic exponents:',float(bracket),float(flow))

# Dense scrambled parities.
D=3*Hupper('.01')
assert D-F(25,72)<F('-.1792')
assert -ln(1-F(1,2**192))[0]<64*F('.0092')
b=exp('.86')[1]*2*(exp(-11)[1]+exp(-22)[1])
traffic=D+ln(b)[1]/3
atom=1/(1+exp('-1.634')[0])
assert traffic<F('-2.98') and atom<F('.837')
assert 1-exp('-5.12')[1]-F('.837')**64>F('.98')
print('Dense failure, traffic, atom:',float(D-F(25,72)),float(traffic),float(atom))
