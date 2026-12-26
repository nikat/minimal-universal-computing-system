"""Exact arithmetic checks, a bounded quotient search and guard synthesis.
No third-party packages. Symbols of merged tables are decimal digits.
"""
from itertools import product
from tag10 import P, C, W, F

def matvec(M,v):
    return [sum(x*y for x,y in zip(r,v)) for r in M]

def characteristic(M):
    # Faddeev-LeVerrier in exact arithmetic
    n=len(M)
    B=[[int(i==j) for j in range(n)] for i in range(n)]
    co=[1]
    for i in range(1,n+1):
        B=[list(x) for x in zip(*(matvec(M,v) for v in zip(*B)))]
        a=-sum(B[j][j] for j in range(n))
        assert a%i==0
        co.append(a//i)
        for j in range(n):B[j][j]+=co[-1]
    assert not any(map(any,B))
    return co

def spectral():
    def vec(x):return [x.count(a) for a in P]
    M=[[p.count(c) for p in P.values()] for c in P]
    for x in [C,W]:
        for i in range(3):
            assert matvec(M,vec(x))==vec(F(x,0)+F(x,1))
            x=F(x,0)+F(x,1)
    def image(w,k=1):
        v=vec(w)
        for _ in range(k):
            v=matvec(M,v)
        return v
    assert image(C,3)==vec(6*C+'z'*4+'e'*8)
    assert image(W,2)==vec('t'*8+'ee') and image(W,3)==vec(8*W)
    a=characteristic(M)
    assert a==[1,0,0,-14,0,0,48,0,0,0,0]
    print('matrix verified, descending coefficients',a)
    # A permutation of a production leaves M fixed but changes behaviour.
    # Empty rule for 0, production 1100 vs 1010 for 1, start 11.
    def path(rule):
        w='11'
        out=[w]
        for _ in range(3):
            w=w[2:]+(rule if w[0]=='1' else '')
            out.append(w)
        return out
    print('same incidence, different histories',path('1100'),path('1010'))

def partitions(a):
    if len(a)==len(P):
        yield a
    else:
        for j in range(max(a)+2):
            yield from partitions(a+(j,))

def quotients():
    # All partitions up to renaming. If two source symbols in a class
    # ask for different mapped appendants, try every distinct representative.
    stats=[[0]*4 for _ in range(11)]
    for a in partitions((0,)):
        n=max(a)+1
        if n==10:continue
        stats[n][0]+=1
        phi=dict(zip(P,map(str,a)))
        tr=str.maketrans(phi)
        cand=[set() for _ in range(n)]
        for c,i in zip(P,a):
            cand[i].add(P[c].translate(tr))
        versions=1
        for s in cand: versions*=len(s)
        stats[n][1]+=versions
        if versions==1:stats[n][2]+=1
        # A necessary filter for literal preservation of all uncut block
        # outputs. Require the projection of the empty appendant as well.
        if '' not in cand[int(phi['e'])]:continue
        cand[int(phi['e'])]={''}
        tests=[(x.translate(tr),q,p,k,F(F(F(x,q),p),k).translate(tr))
               for x,q in ((W,0),(W,1),(W*2,1),(C,0),(C,1))
               for p,k in product(range(2),repeat=2)]
        for rules in product(*cand):
            sub=dict(zip('0123456789',rules))
            T=str.maketrans(sub)
            for x,q,p,k,ans in tests:
                if x[q::2].translate(T)[p::2].translate(T)[k::2].translate(T)!=ans: break
            else: stats[n][3]+=1
    print('size partitions representative_choices consistent_quotients preserved_20_outputs')
    for j in range(1,10):print(j,*stats[j])
    assert sum(s[0] for s in stats)==115975-1
    assert all(s[2]==0 for s in stats[1:10])

def guards():
    # Search the restricted balanced-pair format used in the manuscript.
    # The inactive branch must balance. A firing singleton must live at p=0.
    # At termination p at offsets 0,1 is 1,0 and tested bit 2 must be 0.
    for length in (4,6,8):
        strings=[''.join(x) for x in product(('01','10'),repeat=length//2)]
        solutions=[]
        for test in strings:
            if test[0]!='1' or test[2]!='0':continue
            f=E=0
            flips=[]
            for i,c in enumerate(test):
                flips.append(f)
                sign=int(c)^f
                if E==0 and sign:
                    if (i%2)^f: break
                    f^=1
                else:E+=1-2*sign
            else:
                if E or f:continue
                options={}
                for x in strings:
                    shift=[1-2*(int(bit)^v) for bit,v in zip(x,flips)]
                    d=sum(shift)
                    if d not in (-4,0,4):continue
                    if d==0 and x[0]!='0':continue
                    start=6 if d<0 else 2
                    if min(start+sum(shift[:k]) for k in range(1,length+1))<0:continue
                    options.setdefault(d,[]).append(x)
                if len(options)==3:solutions.append((test,flips,options))
        print('balanced guard length',length,'test choices',len(solutions))
        if length==6:
            expected={-4:'100110',0:'010110',4:'010101'}
            assert any(t=='100110' and all(x in o[d] for d,x in expected.items()) for t,f,o in solutions)
            print('example',next(s for s in solutions if s[0]=='100110'))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    spectral()
    guards()
    quotients()
