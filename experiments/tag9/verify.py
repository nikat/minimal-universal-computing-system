"""Reproduce Tag9 checks. No third-party packages. Run without -O."""
import argparse
from itertools import product
from pathlib import Path
from tag9 import (P,C,W,F,gate,base,Program,standard,valuation,decode,
                  sweep,literal,step)

EXAMPLES={
    "one": Program([0,0,0,0],[]),
    "zero": Program([0,1,0,0],[]),
    "inc": Program([0,0,0,0],[(2,{1:1})]),
    "dec": Program([1,0,0,0],[(2,{0:-1})]),
    "skip": Program([0,0,1,0],[(2,{1:1}),(3,{2:-1})]),
    "six": Program([0]*6,[]),
    "two": Program([0,2,0,0],[]),
    "twice": Program([2,0,0,0],[(2,{0:-1})]),
    "loop": Program([1,0,0,0],[])
}
def cells():
    assert len(P)==9 and set(''.join(P.values()))==set(P)
    for x,q,p,k in product(range(3),range(2),range(2),range(2)):
        b=F(C+'e'*x,q)
        assert b==P['A']+'y'*(4*q)
        c=F(b,p)
        assert c==['GG','yGyezz'][p]+'z'*(2*q)
        assert F(c,k)==('zz' if p>k else C)+'e'*(q+p)
        assert F('zz'+'e'*(1+q),p)=='e'
    for q in range(2):
        assert F(W,q)==['bbbbe','b'][q]
        assert F('bbbbe',q)==W*2
        assert F('b',q)==W*(1-q)
        for m in range(1,33):
            for p in range(2):
                assert F(F(W*(2*m),q),p)==W*(m if q else 4*m)
    for j in range(1,13):
        w='eee'+W*(1<<j)
        while len(w)>1:w,_=sweep(w)
        assert w=='b'
    print('Clock 24 cases, data pairs 128 cases, final powers 1..12 OK')

def normal(E,f,A,B,q):
    """One six-sweep pair, before the exceptional clearing sequence."""
    F0=f
    signs=[[u^F0,A^F0,B^F0] for u in q]
    hits=[]
    for i,bits in enumerate(signs):
        for j,bit in enumerate(bits):
            assert E[i]>=1 or (E[i]==0 and j==2 and bit==0),(i,j,E,bits)
            if E[i]==0:hits.append(i)
            E[i]+=1-2*bit
        assert E[i]>=1
    assert len(hits)<=1
    return f^len(hits)

def gates():
    tests=0
    for n in [4,6]:
        for i in range(n):
            for j in range(n):
                if i==j:continue
                for a in (-1,0,1):
                    A,B,q=gate(n,i,{j:a})
                    for x,y in product(range(3),repeat=2):
                        if x==0 and y+a<0:continue
                        E=[base(h)+4*(x if h==i else y if h==j else 0) for h in range(n)]
                        target=E[:]
                        target[j]+=4*a*(x==0)
                        f=0
                        for t in range(len(A)):
                            f=normal(E,f,int(A[t]),int(B[t]),[int(s[t]) for s in q])
                        assert E==target and f==0
                        tests+=1
    print('Gate cases',tests,'OK')

def check_schedule(p,periods):
    r,g=p.schedule()
    L=len(g)
    E=[base(i)+4*v for i,v in enumerate(p.values)]
    data=list(p.values)
    f=0
    for h in range(periods):
        for i,z in p.gates:
            if data[i]==0:
                for j,a in z.items():
                    data[j]+=a
                    assert data[j]>=0
        for t in range(L//2):
            a,b=g[2*t:2*t+2]
            signs=[g[2*t-pos] for pos in r]
            if data[0]==0 and t==len(p.panel()[0])-6:
                assert not any(data[2:])
                assert E==[2,6+4*data[1]]+[1]*(len(data)-2) and not f
                assert a==b==1 and all(signs)
                return h,valuation(data[1]+2)
            assert E.count(1)<2
            f=normal(E,f,a,b,signs)
        assert not f and E==[base(i)+4*v for i,v in enumerate(data)]
    return None

def source():
    runs=0
    for i in range(4):
        for states,vs,edges,out,answer in [
           (2,[i],[(0,'inc',0,1)],0,i+1),
           (2,[i],[(0,'zero',0,1),(0,'dec',0,1)],0,max(i-1,0)),
           (2,[i,0],[(0,'inc',1,1)],1,1),
           (2,[i],[(0,'zero',0,1),(0,'dec',0,0)],0,0),
           (1,[i],[],0,i)]:
            p=standard(states,vs,edges,out)
            d=p.values[:]
            for _ in range(10000):
                for x,z in p.gates:
                    if d[x]==0:
                        for j,a in z.items():
                            d[j]+=a
                            assert d[j]>=0
                if not d[0]:break
            assert not d[0] and not any(d[2:]) and valuation(d[1]+2)==answer
            runs+=1
    print('Source histories, packing and gates:',runs,'OK')

def run(name,slow=False):
    p=EXAMPLES[name]
    answer=check_schedule(p,3)
    w=p.encode()
    assert w==Path(__file__).with_name('examples').joinpath(name+'.txt').read_text().strip()
    start=w
    r,g=p.schedule()
    t=0
    reports=[]
    # At most two periods in these examples. For the loop, one period.
    for s in range(3*len(g)*(1 if name=='loop' else 2)):
        if len(w)<2:break
        if s%6==0:
            y=decode(w)
            if y!=None:reports.append((t,y))
        w,c=sweep(w)
        t+=c
    if name=='loop':
        assert not reports and len(w)>1 and answer is None
    else:
        assert w=='b' and len(reports)==1 and reports[0][1]==answer[1]
    if slow:
        assert literal(start,t)==(w,t,reports)
    print(name,len(start),len(g),reports,t,w if len(w)<2 else 'prefix',
          'literal' if slow else 'sweeps',flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError("assertions required")
    parser=argparse.ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    parser.add_argument('names',nargs='*')
    args=parser.parse_args()
    cells()
    gates()
    source()
    for n,p in EXAMPLES.items():check_schedule(p,3)
    print('All example schedules OK. Computing physical queues.')
    for name in args.names or list(EXAMPLES)[:7]:
        run(name,args.literal)
