"""Secondary checks on the proof ingredients, independent of the random estimators."""
from qtests import *
from math import tan,atan,tanh,atanh,exp,log,pi,cos
from scipy.optimize import brentq
from tables import save
from walk import walsh
from numpy.polynomial import Polynomial

def anti_check():
    rng=np.random.default_rng(591);rows=[]
    for n in [1,2,3,4,5]:
        pset=[(x,z) for x in range(1<<n) for z in range(1<<n) if (x or z)]
        for trial in range(20):
            P=[pset[t] for t in rng.choice(len(pset),min(11,len(pset)),replace=False)]
            B=[mat(p,n) for p in P]
            maxd=max(sum((x|z)>>i&1 for x,z in P) for i in range(n))
            d=max(sum(anti(p,q) for q in P) for p in P)
            w=min(1/(3*maxd),1/np.sqrt(8*max(1,d)))
            a=2*w
            F=w*np.exp(1j*rng.random((5,len(P)))*2*pi)
            U=[expm(sum(c*b for c,b in zip(row,B))/5) for row in F]
            mult=lambda a:np.linalg.multi_dot(a) if len(a)>1 else a[0]
            z=mult(U).trace();maxq=0;err=0;ratioerr=0
            j=trial%len(P);X=B[j];v=(trial%4)+1
            L=mult(U[:v]);R=mult(U[v:])
            G=F.copy()
            for h,p in enumerate(P):
                if anti(P[j],p):
                    if v<=2:G[:v,h]*=-1
                    else:G[v:,h]*=-1
            W=dense(P,G,n);ratio=abs(W.trace()/z)
            ratioerr=ratio-np.exp(2*min(v,5-v)/5*a*d*w)
            assert ratioerr<1e-12
            for q in rng.choice(len(pset),size=10):
                Q=mat(pset[q],n)
                maxq=max(maxq,abs((Q@L@R).trace()/z))
                mixed=(Q@L@X@R).trace()/z
                expected=((Q@X if v<=2 else X@Q)@W).trace()/z
                err=max(err,abs(mixed-expected))
            assert err<1e-12 and maxq<a+1e-12
            rows.append(dict(n=n,trial=trial,site=maxd*w,mu=w,D=w*d,insert_err=err,bound=a,maxq=maxq,ratio=ratio,ratio_slack=-ratioerr))
    save('twist',rows)
    print('twist',max(z['insert_err'] for z in rows),min(z['ratio_slack'] for z in rows))
def roots():
    rows=[]
    for r in [2,3,4,6,9,16,128]:
        R=tan(pi/(4*(r-1)))
        for n in [5,17,65,257,4097,65537]:
            def f(x):return log(x)+n*log(tan((r-1)*atan(x)))
            t=1 if r==2 else brentq(f,R*(1-1.e-14),tan(7*pi/(16*(r-1))),xtol=1.e-16)
            assert t>R-1.e-15 and abs(f(t))<1.e-8
            rows.append(dict(r=r,n=n,sharp=R,zero=t,ratio=t/R,log_residual=abs(f(t))))
    save('uniform_zeros',rows)
def biased():
    grid=np.linspace(0,1,1001);v=[grid,1+grid]
    for k in range(1,80):
        v.append(-(2*grid*v[k]+(1-grid)*sum(v[j]*v[k-j] for j in range(1,k)))/(k+1))
    value=lambda x:sum(np.abs(t)*x**j for j,t in enumerate(v) if j)
    l=0*grid;h=grid*0+pi/4+1e-7
    for _ in range(45):
        m=(l+h)/2;ii=value(m)<1
        l[ii]=m[ii];h[~ii]=m[~ii]
    from scipy.integrate import quad
    R=np.array([quad(lambda x:1/(1+a+2*a*x+(1-a)*x*x),0,1)[0] for a in grid])
    assert np.min(l-R)>-1.e-11
    save('bias',[dict(a=a,R_ode=r,R_80=y) for a,r,y in zip(grid,R,l)])
    # Exact Walsh norm for many equal weak neighbors via exchangeability.
    from math import comb
    import mpmath as mp
    mp.mp.dps=100
    rows=[]
    for k in (4,16,32,64,128):
        for b in ('.345','.350','.36','.40'):
            h=mp.mpf('7')
            f=[mp.tanh(h+mp.mpf(b)*(k-2*j)/k) for j in range(k+1)]
            mass=0
            for s in range(k+1):
                coef=mp.fsum(f[j]*sum((-1)**d*comb(s,d)*comb(k-s,j-d) for d in range(max(0,j-k+s),min(j,s)+1)) for j in range(k+1))/2**k
                mass+=comb(k,s)*abs(coef)
            rows.append(dict(k=k,b=b,h=7,norm=float(mass),normalized_excess=float((mass-1)/(1-mp.tanh(h)))))
    save('bias_limit',rows);print('biased',rows[-4:])
if __name__=='__main__':anti_check();roots();biased()
