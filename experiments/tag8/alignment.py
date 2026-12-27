"""Finite falsification tests for the alignment lemma in Section 13.
All ranks and Parikh vectors are exact. No dependencies outside Python.
"""
from itertools import product
from collections import Counter
from tag8 import P, C, W, F

def words(a, limit):
    return [''.join(w) for n in range(limit+1) for w in product(a,repeat=n)]

def mul(a, b):
    return [[sum(x*y for x,y in zip(u,v)) for v in zip(*b)] for u in a]

def rank(a):
    r=0
    A=[row[:] for row in a]
    for j in range(len(A)):
        k=next((i for i in range(r,len(A)) if A[i][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        for i in range(r+1,len(A)):
            c,d=A[r][j],A[i][j]
            A[i]=[c*x-d*y for x,y in zip(A[i],A[r])]
        r+=1
    return r

def matrix(p):
    return [[s.count(c) for s in p.values()] for c in p]

def mortality(p):
    m=set()
    while True:
        t={x for x,y in p.items() if set(y)<=m}
        if m==t:return m
        m=t

def lane(p,s):
    w=''.join(p[x] for x in s)
    return tuple(''.join(p[x] for x in w[k::2]) for k in (0,1))

def witness(p,inputs):
    m=mortality(p)
    seen={}
    for u in inputs:
        a,b=lane(p,u)
        if not set(a)<=m:continue
        key=''.join(sorted(a+b))
        first=''.join(sorted(a))
        if key in seen and first!=seen[key][0]:
            return seen[key][1],u
        seen[key]=first,u

def experiment(alphabet,limit,depth,empty=False):
    options=words(alphabet,limit)
    inputs=words(alphabet,depth)
    counts=Counter()
    for rs in product(options,repeat=len(alphabet)-int(empty)):
        p=dict(zip(alphabet,(('',) if empty else ())+rs))
        counts['tables']+=1
        if witness(p,inputs) is None:continue
        M=matrix(p)
        nullity=len(p)-rank(mul(mul(M,M),M))
        counts['witnesses']+=1
        assert nullity>=3,p
    print(alphabet,limit,depth,'fixed eraser' if empty else 'all',
          'tables',counts['tables'],'with witnesses',counts['witnesses'])

def tag8():
    M=matrix(P)
    M2=mul(M,M)
    M3=mul(M2,M)
    assert len(P)-rank(M3)==3
    def col(s):return [[s.count(c)] for c in P]
    assert mul(M3,col(C+'e'))==col((C+'e')*6)
    assert mul(M2,col(W))==col(W*5)
    for q in (0,1):
        u=F(C,q)[1::2]
        a,b=lane(P,u)
        assert (a,b)==('e'*(1+q),C+'e'*(1-q))
        print('Tag8',q,u,a,b)
    print('Tag8 nullity(M^3) = 3, both eigenvector identities OK')

def omissions():
    p={'e':'','z':'e','b':'zb'}
    M=matrix(p)
    assert 3-rank(mul(mul(M,M),M))==2
    assert lane(p,'b')==('e','zb') and lane(p,'bb')==('ee','zbzb')
    assert lane(p,'bz')==('e','zb') and lane(p,'zb')==('zb','e')
    print('Two omissions of hypotheses have counterexamples')

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    tag8()
    omissions()
    experiment('abc',3,3)
    experiment('abcd',2,3,True)
