"""Generate manuscript figures from the CSVs in the current directory."""
import argparse
import csv
from pathlib import Path
from random import Random

import numpy as np
from matplotlib.colors import ListedColormap

from figure_style import (BLACK, BLUE, DASH, DOT, GREY, PALE, PLUM, RUST, TEAL,
                          axes, canvas, letter, logaxis, matrix, read, save, text)


def codefig():
    fig = canvas(273)
    letter(fig,1,7,'a')
    # The binary equal-activity witness has r-1 copies of each unit
    # column and one all-ones column. Show the first illustrated instance.
    n, r = 5, 4
    witness = np.column_stack((np.repeat(np.eye(n), r-1, axis=1), 2*np.ones(n)))
    a = axes(fig,38,26,176,55)
    matrix(a,witness,ListedColormap(['white',BLUE,TEAL]),vmax=2)
    a.set_xticks([.5,3.5,6.5,9.5,12.5,15.5],[1,4,7,10,13,16])
    a.set_yticks(np.arange(5)+.5,[1,2,3,4,5])
    a.set(xlabel='Variable',ylabel='Check')
    for j in range(3,16,3):
        a.axvline(j,lw=.47,color='#8f9aa3')
    text(fig,120,14,'Three copies of each unit column',size=7.65)
    a.annotate('Shared',xy=(15.5,.1),xytext=(15.5,-1.37),ha='center',va='center',
               arrowprops=dict(arrowstyle='-',lw=.55,color=TEAL),fontsize=7.4,color=TEAL)
    letter(fig,239,7,'b')
    b = axes(fig,283,8,176,83)
    x = read('uniform_zeros')
    logaxis(b,'x',[1,2,3,4,5],(3.2,1.1e5))
    logaxis(b,'y',[-5,-4,-3,-2,-1,0],(5.3e-6,1.3))
    for width,col,mark in [(128,PLUM,'^'),(6,BLUE,'s'),(3,TEAL,'o')]:
        v = x[x['r']==width]
        b.plot(v['n'],v['ratio']-1,marker=mark,color=col,lw=.92,
               label=fr'$r={width}$',ms=3,mew=.35)
    b.set(xlabel=r'Number of checks, $n$',ylabel=r'Zero excess, $t_0/R_r-1$')
    b.legend(loc='upper right',handlelength=1.35,labelspacing=.27,fontsize=7.4)
    letter(fig,1,140,'c')
    source = Path(__file__).resolve().parents[1] / 'benchmarks' / 'deletion' / 'reference'
    c = axes(fig,44,147,170,94)
    logaxis(c,'x',[2,3,4],(1e2,3.8e4))
    logaxis(c,'y',[-4,-3,-2],(2.4e-4,1.3e-2))
    c.axhspan(.0065,.0095,facecolor=PALE,edgecolor='none')
    c.text(1.45e2,.0079,'Activity range',va='center',fontsize=7.15)
    c.set(xlabel=r'Maximum column degree, $c$',ylabel='Barvinok–Regts radius')
    letter(fig,239,140,'d')
    d = axes(fig,283,147,176,94)
    logaxis(d,'y',[-8,-5,-2,1,4],(6e-9,1.8e5))
    d.set_xscale('log',base=2)
    d.set_xticks([1,2,4,8,16],['1','2','4','8','16'])
    d.set(xlim=(.93,17.4),xlabel='Activity multiplier',ylabel=r'Error bound on $\log W$')
    scale = np.geomspace(1,16,128)
    for name,file,r,q,col,marker in [('A','asymmetric',5,.048,BLUE,'o'),
                                     ('B','cubic',6,.060,RUST,'s')]:
        with (source / (file+'.csv')).open() as stream:
            rows = [row for row in csv.DictReader(stream)
                    if row.get('algorithm','active')=='active']
        degree = [int(row['c']) for row in rows]
        prior = [float(row['BR']) for row in rows]
        c.plot(degree,prior,marker=marker,ms=3.4,lw=.95,color=col,
               label=fr'{name}, $r={r}$')
        m = max(int(row['columns']) for row in rows)
        error = m*(scale*q)**9/(9*(1-scale*q))
        d.plot(scale,error,color=col,lw=1.05,marker=marker,ms=3.25,
               markevery=[0,32,64,95,127],label=f'{name}, {m:,} variables')
    c.legend(loc='lower left',fontsize=7.3,handlelength=1.35)
    d.legend(loc='upper left',fontsize=7.3,handlelength=1.35)
    save(fig,'codefig','Sharpness, column degrees and degree-eight certificates')


def mixfig():
    fig = canvas(176)
    letter(fig,1,7,'a')
    a = axes(fig,34,11,120,92)
    diff = axes(fig,34,110,120,37)
    v = read('bias')
    x = v['a']
    limit = np.log(2)/2
    a.fill_between(x,v['R_ode'],v['R_80'],color='#c6dedb',lw=0)
    a.plot(x,v['R_80'],color=TEAL,label='Taylor, 80 terms')
    a.plot(x,v['R_ode'],color=BLUE,ls=DASH,label='Integral bound')
    a.axhline(limit,color=GREY,ls=DOT,lw=.78)
    a.set(xlim=(0,1),ylim=(.3,.83),xticks=[],yticks=[.4,.6,.8],ylabel='Interaction radius')
    a.spines['bottom'].set_visible(False)
    a.text(.045,.375,r'$\log(2)/2$',color=GREY,fontsize=7.6)
    a.legend(loc='upper right',handlelength=1.4)
    delta = v['R_80']-v['R_ode']
    diff.fill_between(x,0,delta,color=TEAL,lw=0,alpha=.16)
    diff.plot(x,delta,c=TEAL,lw=.92)
    diff.set(xlim=(0,1),ylim=(0,.0375),yticks=[0,.03],yticklabels=['0','0.03'],
             xticks=[0,.5,1],xticklabels=['0','0.5','1'],ylabel='Gap',
             xlabel=r'Base magnetization, $a$')

    letter(fig,167,7,'b')
    b = axes(fig,196,11,106,136)
    rank = read('rank')
    parity = rank[rank['kind']=='parity']
    n = parity['n']
    b.axhline(1,color=GREY,lw=.75,ls=DOT)
    b.plot(n,parity['dobrushin'],color=RUST,marker='s',ms=3.3)
    b.plot(n,parity['rho'],color=TEAL,marker='o',ms=3.3)
    b.text(3.13,3.55,'Dobrushin',color=RUST)
    b.text(6.6,.16,'Walsh',color=TEAL)
    b.set(xlim=(2.7,9.3),xticks=n,ylim=(0,5.25),yticks=np.arange(6),
          xlabel=r'Spins, $n$',ylabel='Absolute row sum')
    letter(fig,314,7,'c')
    c = axes(fig,350,11,111,136)
    for key,color,label,mark,ls in [
        ('quarter_bound',BLUE,'Rank bound','s',DASH),
        ('mean_updates',PLUM,'Perfect draw','^','-'),
        ('quarter_exact',TEAL,'Exact mixing','o','-')]:
        c.plot(n,parity[key],marker=mark,ms=3.15,c=color,lw=1.0,ls=ls,
               mfc='white' if key=='quarter_bound' else color,label=label)
    c.set(xticks=n,xlim=(2.7,9.3),ylim=(0,86),yticks=[0,20,40,60,80],
          xlabel=r'Spins, $n$',ylabel='Single-site updates')
    c.legend(loc='upper left',fontsize=7.35,handlelength=1.45)
    save(fig,'mixfig','Biased Walsh rows, the Dobrushin criterion and parity mixing')


def weights_axis(ax, fields=True):
    ax.set_xscale('log',base=2)
    ax.set_xlim(.79,160)
    vals = [1,2,4,8,16,32,64,128]
    ax.set_xticks(vals,vals)
    if fields:
        ax.set_xlabel(r'String weight, $k$')
    else:
        ax.tick_params(labelbottom=False)


def pauli():
    from qtests import clique

    fig = canvas(279)
    letter(fig,1,7,'a')
    a = axes(fig,38,21,169,84.5)
    strings = clique(4)
    ops = np.array([[(x>>i&1) + 2*(z>>i&1) for i in range(10)] for x,z in strings])
    assert np.all((ops>0).sum(axis=1)==4)
    assert np.all((ops==1).sum(axis=0)==1) and np.all((ops==2).sum(axis=0)==1)
    matrix(a,ops,ListedColormap(['white',BLUE,TEAL]),vmax=2)
    for i,j in zip(*np.where(ops!=0)):
        a.text(j+.5,i+.5,'XZ'[ops[i,j]-1],ha='center',va='center',
               color='white',fontsize=8.6)
    a.set_xticks(np.arange(10)+.5,np.arange(1,11))
    a.set_yticks(np.arange(5)+.5,[fr'$P_{i}$' for i in range(1,6)])
    a.set(xlabel='Qubit',ylabel='Pauli string')
    letter(fig,233,7,'b')
    b = axes(fig,277,11,181,94.5)
    z = read('quantum_zeros')
    k = np.geomspace(1,128,500)
    weights_axis(b)
    b.set_yscale('log')
    b.set(ylim=(.045,2.95),ylabel=r'Scaled radius, $2|z|$')
    b.set_yticks([.05,.1,.3,1,2],['0.05','0.1','0.3','1','2'])
    b.minorticks_off()
    b.plot(k,np.pi/np.sqrt(k+1),color=BLUE)
    b.plot(z['k'],z['L_at_zero'],'o',mec=BLUE,mfc='white',mew=.85)
    b.plot(k,np.minimum(1/3,1/np.sqrt(2*k)),color=TEAL)
    b.text(6.6,1.54,'Nearest zero',color=BLUE)
    b.text(1,.123,'Sufficient radius',color=TEAL)
    letter(fig,1,150,'c')
    c = axes(fig,38,159,169,90)
    t = read('quantum_ordered')
    for key, col, mark, name, shift in [('log',BLUE,'o','Log trace',-.092),
                                       ('moment',TEAL,'s','Pauli moment',.092)]:
        v = t[t['query']==key]
        assert list(zip(v['n'],v['slices'])) == [(n,m) for n in (1,2,3) for m in (1,3)]
        c.plot(np.arange(6)+shift,v['zscore'],mark,color=col,label=name,ms=4.2,mew=.35)
    c.legend(loc='upper right',handlelength=.65,handletextpad=.22,fontsize=7.2)
    for cut in (1.5,3.5):
        c.axvline(cut,color=PALE,ls=DOT,lw=.62,zorder=0)
    c.set_xticks(np.arange(6),['1','3']*3)
    c.set(xlim=(-.48,5.48),ylim=(0,2.48),yticks=[0,.5,1,1.5,2],
          yticklabels=['0','0.5','1','1.5','2'],ylabel='Error / estimated s.e.',
          xlabel='Time slices')
    for i,name in enumerate(['1 qubit','2 qubits','3 qubits']):
        c.text(.5+2*i,2.60,name,ha='center',va='bottom',fontsize=7.6)

    letter(fig,233,150,'d')
    d = axes(fig,277,153,181,54)
    calls = axes(fig,277,216,181,33)
    mc = read('quantum_mc')
    weights_axis(d,False)
    weights_axis(calls)
    d.axhline(0,color=GREY,ls=DOT,lw=.65)
    d.errorbar(mc['k'],1e4*(mc['est']-mc['truth']),1e4*mc['SE'],fmt='o',ms=3.45,
               elinewidth=.78,capsize=2,color=BLUE)
    d.set(ylim=(-6.55,6.55),yticks=[-5,0,5],ylabel=r'Error ($10^{-4}$)')
    calls.plot(mc['k'],mc['calls'],marker='o',color=TEAL,ms=3.25,lw=.94)
    calls.set(ylim=(.95,1.81),yticks=[1,1.4,1.8],yticklabels=['1','1.4','1.8'],
              ylabel='Calls')
    save(fig,'pauli','Anticommuting strings, time-ordered query errors and sampling cost')


def recovery_example():
    """Reconstruct the first dense trial and express its masks in the recovered basis."""
    from recover import Linear, random_basis, recover
    from recovery_masks import build, explicit
    from functools import reduce
    from operator import xor

    side,seed = 4,809
    n = side**2
    edges,_,nb,_,h,d,*_ = build(side,seed)
    rng = Random(seed+18)
    basis = random_basis(3*n,rng)
    items = [(reduce(xor,(basis[i] for i in mask),0),w) for mask,w in explicit(nb,h,d)]
    rng.shuffle(items)
    groups,recovered_edges = recover(items,n)
    # Use the known vertex order for display only, after blind recovery.
    x = basis[:n]
    assert set(x)==set(groups)
    a,b,ab = zip(*(groups[v] for v in x))
    pairs = [x[i]^x[j] for i,j in edges]
    masks = x + [s^t for s,t in zip(x,a)] + list(a+b+ab) + pairs
    assert set(masks)==set(dict(items)) and len(pairs)==len(recovered_edges)
    inverse = Linear()
    for i,mask in enumerate(x+list(a+b)):
        assert inverse.insert(mask,1<<i)
    decoded = [inverse.normal(m) for m in masks]
    assert not any(rem for rem,_ in decoded)
    def bits(words):
        return np.array([[(word>>i)&1 for word in words] for i in range(3*n)])
    raw, rec = bits(masks),bits([v for _,v in decoded])
    assert raw.shape == rec.shape == (48,104)
    assert np.bincount(rec.sum(0)).tolist() == [0,48,56]
    return raw, rec


def recovery():
    fig = canvas(273)
    raw, rec = recovery_example()
    dense = read('gl_recovery')
    sparse = read('sparse_recovery')
    assert abs(raw.sum(0).mean()-dense['mean_support'][0]) < 1e-10
    letter(fig,1,7,'a')
    for i,(left,arr,col,name) in enumerate([(31,raw,BLUE,'Physical coordinates'),
                                          (273,rec,TEAL,'Recovered coordinates')]):
        a = axes(fig,left,18,187.2,86.4)
        matrix(a,arr,ListedColormap(['white',col]),grid=0,frame=.55)
        a.set_title(name,fontsize=8.1,pad=4.5)
        for u in range(16,81,16):
            a.axvline(u,color='#919ea8',lw=.48)
        a.set_xticks([8,24,40,56,72,92],[r'$x$',r'$xA$',r'$A$',r'$B$',r'$AB$',r'$xx^\prime$'])
        a.tick_params(axis='x',length=0,pad=3.7)
        if i==0:
            a.set_yticks([.5,15.5,31.5,47.5],[1,16,32,48])
            a.set_ylabel('Bit')
        else:
            a.set_yticks([8,24,40],[r'$x$',r'$A$',r'$B$'])
            a.tick_params(axis='y',length=0,pad=5)
            for u in (16,32):
                a.axhline(u,color='#919ea8',lw=.48)
    letter(fig,1,141,'b')
    b = axes(fig,31,147,187.2,96)
    for arr,col,lab in [(raw,BLUE,'Physical'),(rec,TEAL,'Recovered')]:
        v,count = np.unique(arr.sum(0),return_counts=True)
        b.bar(v,count,width=.81,color=col,lw=0,label=lab)
    b.set(xlim=(0,38),ylim=(0,70),xticks=[1,5,10,15,20,25,30,35],
          yticks=[0,20,40,60],ylabel='Factors',xlabel='Bits in factor')
    b.legend(loc='upper right')
    letter(fig,236,141,'c')
    c = axes(fig,273,147,187.2,96)
    # Wall time varies when drawing figures from a fresh benchmark run.
    timings = np.concatenate((dense['seconds'], sparse['seconds']))
    lo, hi = min(2.5e-4, .75*timings.min()), max(2.9, 1.4*timings.max())
    logaxis(c,'y',np.arange(np.ceil(np.log10(lo)),1+np.floor(np.log10(hi))),(lo,hi))
    c.set_xscale('log',base=2)
    for values,col,mark,lab in [(dense,BLUE,'o','Dense'),(sparse,TEAL,'s','Sparse')]:
        n = np.unique(values['spins'])
        seconds = np.array([values['seconds'][values['spins']==s] for s in n])
        assert seconds.shape==(len(n),3)
        c.plot(n,seconds.mean(1),color=col,lw=.95)
        for j in range(3):
            c.plot(n*2.**(.079*(j-1)),seconds[:,j],mark,color=col,ms=3.2,
                   alpha=.82,mew=.25,label=lab if j==0 else '')
    c.set(xlim=(38,4100),ylabel='Recovery time (s)',xlabel='Physical bits')
    c.set_xticks([48,192,768,1728,3072],['48','192','768','1,728','3,072'])
    c.legend(loc='upper left',handlelength=1)
    save(fig,'recovery','A parity model before and after coordinate recovery')


if __name__ == '__main__':
    plots = {f.__name__:f for f in (codefig,mixfig,pauli,recovery)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plot',nargs='?',choices=list(plots))
    selected = parser.parse_args().plot
    for name,draw in plots.items():
        if selected in (None,name):
            draw()
