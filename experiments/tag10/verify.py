"""Deterministic independent checks.  Run python3 verify.py [--literal]."""
from itertools import product
from random import Random
import argparse
import re
from tag10 import P, C, W, F, step, sweep, decode, Program, literal, standard, reversible

def local():
    assert len(P)==10 and set(''.join(P.values()))<=P.keys()
    assert step('') is None and step('e') is None and step('ze')=='e'
    for q,p,k in product(range(2),repeat=3):
        for x in (0,1,2):
            a=F(C+'e'*x,q)
            b=F(a,p)
            assert a==P['A']+'yyyy'*q
            assert b==('GG','yGyezz')[p]+'zz'*q
            assert F(b,k)==('zz' if p and not k else C)+'e'*(q+p)
    for p,k in product(range(2),repeat=2):
        for w,s,y,ans in [(W,0,('tttt','etet')[p],'' if p and not k else W*2),
                          (W,1,'t','' if k else W),(W*2,1,'tt',W)]:
            assert len(F(w,s))%2==0 and F(F(w,s),p)==y and F(y,k)==ans
    print('local: 24 clock and 12 data cases')

def clock():
    count=0
    for L in (2,4,8):
        for g in product(range(2),repeat=L):
            m=[list(g)]
            for i in range(L+1):
                a=m[-1]
                m.append([v^a[j-1] for j,v in enumerate(a)])
            assert not any(m[L])
            for t in range(L):
                x=[m[i][t]^m[i+1][t] for i in range(1,L+1)]
                for u in (0,1):
                    p=u^m[1][t]
                    q=u
                    for i,b in enumerate(x,1):
                        if i&(i-1)==0:
                            assert (q^p)==(g[t]^g[t-i])
                        assert q^p == m[i][(t+1)%L]^m[i+1][(t+1)%L]
                        q ^= b
                    assert q==p
                    count+=1
    print('clock: all cyclic streams at lengths 2,4,8;',count,'transitions')

def gates_at_source(a,x):
    for j,changes in a.gates:
        if not x[j]:
            for k,d in changes.items():
                x[k]+=d
                assert x[k]>=0

def source():
    # Independent source simulation. Includes a join and both zero/positive routes.
    for j in range(5):
        for halt_early in (False,True):
            a=standard(3,[j,0],[(0,'zero',0,2),(0,'dec',0,1),
                (1,'nop',None,2) if halt_early else (1,'inc',1,2)],1)
            v=a.values.copy()
            for _ in range(100):
                if not v[a.halt]:
                    break
                gates_at_source(a,v)
            assert not v[a.halt]
            assert v[:4]==[int(j>0 and not halt_early),max(0,j-1),14 if j else 4,0]
    for j in range(6):
        p=reversible(2,[j],[(0,'inc',0,1)],0)
        v=p.values.copy()
        gates_at_source(p,v)
        assert v[0]==j+1 and v[p.halt]==0
    print('source: 10 history simulations and 6 reversible increments')

def abstract(p,periods):
    # Ignore g as a storage device. Use only its explicitly shifted signs,
    # and check the result against the *original* gate list.
    r,g=p.schedule()
    L=len(g)
    x=p.values.copy()
    E=[6]+[2+4*w for w in x]
    flip=0
    for period in range(periods):
        assert not flip
        if period and x[p.halt]==0:
            assert E==[2]+[2+4*w for w in x]
            for t in range(8):
                E=[e+1-2*g[t-d] for d,e in zip(r,E)]
                if t<7: assert E[0]>0
            assert E[0]==0 and E[1]==2+4*x[0]
            assert g[8]==g[0]==1 and all(not g[8-d] for d in r[1:])
            return x[0]
        assert E==[6]+[2+4*w for w in x]
        for t,b in enumerate(g):
            s=[flip^g[t-d] for d in r]
            h=[i for i,e in enumerate(E) if s[i] and not e]
            assert not h or (len(h)==1 and not (b^flip))
            assert E[0]>0
            E=[max(0,e+1-2*z) for e,z in zip(E,s)]
            flip^=bool(h)
        gates_at_source(p,x)
        assert E==[6-4*(not x[p.halt])]+[2+4*w for w in x] and flip==0
    return None

def schedules():
    n=0
    for a,b,c,q,d,e in product(range(3),range(3),range(3),range(2),range(-1,2),range(-1,2)):
        if b==0 and min(a+d,c+e)<0:continue
        prog=Program([a,b,c,q],3,[(1,{i:z for i,z in [(0,d),(2,e)] if z})])
        assert abstract(prog,1+int(not q))==(None if q else a+(not b)*d)
        n+=1
    rng=Random(17)
    for _ in range(12):
        # Synthesize valid gates with mutable tests, including the output register.
        v=[rng.randrange(3) for _ in range(3)]+[0]
        y=v[:]
        gs=[]
        for _ in range(5):
            i=rng.randrange(3)
            delta={j:rng.choice([-1,1] if y[j] or y[i] else [1]) for j in range(3) if i!=j}
            gs.append((i,delta))
            if not y[i]:
                for j,d in delta.items():y[j]+=d
        assert abstract(Program(v,3,gs),2)==y[0]
    print('shifted signs:',n,'one-gate schedules and 12 five-gate schedules')

cases={'return1':(Program([1,0],1,[]),1,1),'plus':(Program([0,0],1,[(1,{0:1})]),1,1),
       'minus':(Program([1,0],1,[(1,{0:-1})]),0,1),'stop':(Program([0,1],1,[(0,{1:-1})]),0,1),
       'twice':(Program([0,2],1,[(0,{1:-1})]),0,2),'loop':(Program([0,1],1,[]),None,3),
       'branch':(Program([0,0,1],1,[(2,{0:1})]),0,1)}

def check_case(name,slow):
    p,val,nper=cases[name]
    r,g=p.schedule()
    L=len(g)
    w=initial=p.encode()
    count=0
    hits=[]
    flip=0
    E=[6]+[2+4*v for v in p.values]
    # At every ordinary boundary independently parse tile counts and compare
    # the physical queue to the closed-form shift computation.
    for t in range(L*nper+(8 if val is not None else 0)):
        assert decode(w) is None
        assert [len(z[0]) for z in re.finditer('(?:'+W+')+',w)]==[16<<e for e in E]
        assert w.count('A')==2*L-(flip^g[t%L-1])
        signs=[flip^g[(t-d)%L] for d in r]
        hit=sum(s and e==0 for s,e in zip(signs,E))
        assert hit<=1 and (not hit or g[t%L]==flip)
        E=[max(0,e+1-2*s) for s,e in zip(signs,E)]
        flip^=hit
        for _ in range(3):
            w,c=sweep(w)
            count+=c
    if val is not None:
        assert decode(w)==val
        hits.append((count,val))
        for j in range(7):
            w,c=sweep(w)
            count+=c
            assert decode(w) is None
            if j==2: assert w.count('A')==14 and 'a' not in w
            if j==5: assert len(w)%2==0 and w.count('z')==14 and set(w)==set('ze')
        assert w=='e'*7
        count+=3
        w='e'
    else:
        assert decode(w) is None and len(w)>1 and E==[6,2,6] and flip==0
    if slow:
        assert literal(initial,count)==(w,count,hits)
    print(name,len(initial),L,hits,count,w if len(w)<2 else 'prefix',('deque' if slow else 'sweeps'),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    parser.add_argument('names',nargs='*')
    args=parser.parse_args()
    if not __debug__: raise RuntimeError('Enable assertions')
    local()
    clock()
    source()
    schedules()
    print('case initial_length period reports steps last mode')
    for key in args.names or cases:
        check_case(key,args.literal)
