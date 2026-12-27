"""Independent checks. Run inside the directory after making the scan logs."""
from itertools import product
from collections import Counter, deque
from pathlib import Path
from six import macro, charge, compile_bits, rules, orbit, lift, step, decode, decides_three

def literal(p,w,ticks):
    w=deque(w)
    peak=len(w)
    for t in range(ticks):
        if len(w)<2:break
        a=w.popleft()
        w.popleft()
        w.extend(p[a])
        peak=max(peak,len(w))
    return ''.join(w),peak

def seeds():
    # Reconstruct the literal word from the projected seed, filling skips by a.
    for k in (2,3,4,6):
        lines=Path('scan%d.txt'%k).read_text().splitlines()[2:]
        assert len(lines)==30
        for rank,line in enumerate(lines):
            score,t,h,s,_,_,_,code=line.split()
            s=int(s)
            q=s//2
            w=''
            while q:
                q,letter=divmod(q-1,k)
                w+=chr(97+letter)+'a'
            if s%2:w=w[:-1]
            p=dict(zip('abcdef',[v.replace('-','') for v in code.split('/')]))
            u,pk=literal(p,w,int(t)-1)
            assert len(u)>=2 and max(pk,len(u)-2+len(p[u[0]]))==int(h)
            v=u[2:]+p[u[0]]
            assert len(v)==1 and int(t)*int(h)==int(score)
            if not rank: print('scout',k,code,w,t,h,v)
    print('120 ranked singleton witnesses replayed literally')

def finite():
    count=0
    for r,x,y in product((3,5),range(1,81),range(1,49)):
        n,mid=charge(x,y,r)
        w='a'*x+'ef'*y
        v='bc'*((x+1)//2)+'d'*((4 if x%2 else 1)*y)
        v=v[x%2:]
        w,_=literal(rules(r),w,(x+1)//2+y)
        assert w==v and len(w)==mid
        w,_=literal(rules(r),w,n-(x+1)//2-y)
        a,b=macro(x,y,r)
        assert w=='a'*a+'ef'*b
        count+=1
    print(count,'two-sweep identities replayed literally')
    for r,y in product((3,5),range(1,33)):
        for t in range(10):
            seen=set()
            for z in range(2**t):
                x=3*(2**t)+z
                u=x
                v=y
                bits=[]
                for _ in range(t):
                    assert u>0
                    bits.append(u%2)
                    u,v=macro(u,v,r)
                assert u>0 and compile_bits(bits,y,r)==x
                seen.add(tuple(bits))
            assert len(seen)==2**t
    print('all finite binary control words up to length 9, 32 suffix lengths, r = 3 and 5')
    # Check the constant sign of the barrier at r=3 and verify the decision
    # procedure against literal halts, exact repeats, or the escaping tail.
    cases=0
    for x,y in product(range(1,81),range(1,40)):
        result=orbit(x,y,3,300)
        assert result[0] in ('halt','escape','repeat')
        assert decides_three(x,y)==(result[0]=='halt')
        if result[0]=='halt':
            s,_=literal(rules(3),'a'*x+'ef'*y,result[4]-1)
            assert s=='ef' and step(s,3)=='d'
        cases+=1
    print(cases,'small r = 3 decisions agree with macro orbits')
    checks=0
    for r,x,y in product((3,5),range(1,26),range(1,14)):
        w='a'*x+'ef'*y
        reports=[]
        for t in range(1500):
            v=decode(w)
            if v!=None:reports.append(v)
            if len(w)<2:break
            w=step(w,r)
        if len(w)<2:
            assert w=='d' and len(reports)==1
            u=orbit(x,y,r,1500)
            assert u[0]=='halt' and u[4]==t and reports==[u[5]]
            checks+=1
        else:assert len(reports)<=1
    print(checks,'singleton runs with every literal observation checked')
    for x in (1,2,3,15,17,2479):
        for value in (0,1,2,5,10,20,100):
            y=lift(x,0,value)
            v=orbit(x,y)
            assert v[0]=='halt' and v[5]==value
    print('42 arithmetic witness lifts up to output 100')
    for line in Path('replay.txt').read_text().splitlines():
        f=line.split()
        x,y=map(int,f[:2])
        v=orbit(x,y)
        if v[0]=='escape':
            assert 'final' not in f and 'report' not in f
        else:
            assert v[0]=='halt' and f[-1]=='d' and int(f[3])==v[5]
            assert f.count('report')==1 and int(f[7])==v[4]
            assert int(f[5])==v[4]-(6*(1<<v[5])-1)
    print('C++ literal log agrees on answers, report times and halt times')

def scan():
    results=[orbit(x,1,5,500) for x in range(1,3001)]
    print('r = 5, y = 1, x = 1..3000, 500 macros',dict(Counter(z[0] for z in results)))
    print('longest terminating witness (macros, x, steps)',
          max((v[1],x,v[4]) for x,v in enumerate(results,1) if v[0]=='halt'))
    for x in [1,3,5,15,2479]:
        v=orbit(x,1)
        print('x =',x,'y = 1',v[0],'macros',v[1],'peak boundary length',v[3])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    seeds()
    finite()
    scan()
