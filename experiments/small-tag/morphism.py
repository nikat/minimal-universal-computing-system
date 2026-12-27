"""Fixed-depth iteration of a chosen nonerasing binary morphism on 3 letters."""
from itertools import product
from collections import deque
import re

def pad(s):
    return ''.join(x+'b' for x in s)

def table(c,d):
    assert c and d and set(c+d)<=set('cd')
    return {'b':'b','c':pad(c),'d':pad(d)}

def encode(k,s):
    assert k>=0 and s and set(s)<=set('cd')
    return 'b'*(1<<k)+pad(s)

def observe(w):
    return w[1::2] if re.fullmatch('b(?:[cd]b)+',w) else None

def check(c,d,k,s):
    w=deque(encode(k,s))
    p=table(c,d)
    expected=s
    for _ in range(k):
        expected=''.join(c if x=='c' else d for x in expected)
    hits=[]
    t=0
    while True:
        if len(w)>1 and w[0]=='b' and w[1]!='b' and w[-2]!='b':
            value=observe(''.join(w))
            if value is not None:hits.append((t,value))
        if len(w)<2:break
        x=w.popleft()
        w.popleft()
        w.extend(p[x])
        t+=1
    assert len(hits)==1 and hits[0][1]==expected and ''.join(w)=='b'
    assert t-hits[0][0]==2*len(expected)
    return len(expected), t

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    options=[''.join(w) for k in [1,2] for w in product('cd',repeat=k)]
    count=0
    for c,d,k,s in product(options,options,range(6),options):
        check(c,d,k,s)
        count+=1
    print(count,'literal runs over 36 binary morphisms checked, including k=0')
    for k in [1,3,8,16]:
        n,t=check('cd','c',k,'c')
        print('Fibonacci substitution',k,'symbols',n,'steps',t,'final b')
