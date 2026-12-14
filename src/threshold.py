"""Generate the explicit zero witnesses and their two-panel figure."""
import numpy as np
from figure_style import (BLUE, DASH, GREY, RUST, TEAL, axes, canvas, letter,
                          logaxis, read, save)


def zeros():
    fig = canvas(135)
    sample = read('sharp')
    n = sample['n']
    letter(fig,1,7,'a')
    a = axes(fig,39,9,175,97)
    logaxis(a,'x',[0,2,4,6],(.70,1.9e6))
    a.set(xlabel=r'Polynomial degree, $d$', ylabel=r'Scaled radius, $|\lambda|L$',
          ylim=(0,1.23))
    a.set_yticks([0,.4,np.pi/4,1.2],['0','0.4',r'$\pi/4$','1.2'])
    d = np.geomspace(1,1.9e6,550)
    a.fill_between(d,0,np.pi/4,color=TEAL,alpha=.065,lw=0)
    a.plot(d,np.pi/4*np.ones_like(d),color=TEAL,lw=1.1)
    a.plot(d,.55/np.sqrt(d),color=RUST,lw=1.08)
    a.plot(n,sample['L'],'o',mfc='white',mec=BLUE,mew=.86,ms=3.7)
    a.text(170,.98,'Explicit zeros',color=BLUE)
    a.text(98,.56,'Sharp bound',color=TEAL)
    a.text(15,.213,'Barvinok (2017)',color=RUST)
    letter(fig,239,7,'b')
    b = axes(fig,280,9,179,97)
    logaxis(b,'x',[1,2,3,4,5,6],(3.2,1.85e6))
    logaxis(b,'y',[-6,-4,-2,0],(3.9e-7,1.03))
    b.set(xlabel=r'Number of spins, $n$', ylabel=r'Excess above $\pi/4$')
    b.plot(n,sample['excess'],'o-',c=BLUE,lw=1,ms=3.3)
    b.plot(n,sample['alpha'],'s',c=GREY,ls=DASH,mfc='white',mew=.7,ms=3,lw=.82)
    b.text(620,.033,r'$L-\pi/4$',color=BLUE,fontsize=8.5)
    b.text(21,.000235,r'Correction $\alpha$',color=GREY)
    save(fig,'threshold','A sharp degree-independent disk and the approach of explicit zeros')


if __name__=='__main__':
    from math import atan,exp,log,tan,pi
    from tables import save as save_table
    from walk import exact
    rows=[]
    for n in (5,17,65,257,1025,4097,16385,65537,1048577):
        b=pi/4+log(n)/(2*n);a=atan(exp(-n*log(tan(b))))
        row=dict(n=n,beta=b,alpha=a,L=a+b,excess=a+b-pi/4,relative_identity_error=abs(1-exp(n*log(tan(b))+log(tan(a)))))
        if n<20:
            J={(1<<n)-1:1j*a}
            J.update({1<<i:1j*b for i in range(n)})
            row['direct_abs_Z']=abs(np.exp(exact(J,n)[0]))
        else:row['direct_abs_Z']=''
        rows.append(row)
    save_table('sharp',rows)
    zeros()
