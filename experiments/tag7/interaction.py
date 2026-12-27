"""Two independent input blocks, a synchronized branch and binary storage.
The production table and the single-word decoder are imported unchanged.
"""
from collections import Counter
from itertools import product
from hybrid import P, macro, expand, step, decode, replay

X=('a'*24+'D','a'*9+'DCaaa')
Y=('a'*12+'DC','a'*7+'Da')
L=('DaCaD','DDCaa')
R=('CCaDa','aCCaD')
U=('a'*10+'D'+'a'*8,'aaa')
V=('aDaaaaa','aaaaaDa')
TRUE='aaaaaDC'+'a'*9
FALSE='a'*11+'DCaaa'

def memory(bits,phase=0):
    return ('aa','a')[phase]+''.join((X,Y)[phase][i] for i in bits)

def literal_pair(w,silent=False):
    for _ in range(2):
        for _ in range((len(w)+1)//2):
            if silent:assert decode(w) is None
            w=step(w)
            assert w is not None
    return w

def storage():
    cases=0
    for n in range(1,10):
        for bits in product(range(2),repeat=n):
            a,b=(memory(bits,p) for p in range(2))
            assert macro(a)==b and macro(b)==a
            assert literal_pair(expand(a),True)==expand(b)
            assert literal_pair(expand(b),True)==expand(a)
            cases+=1
    print('Silent binary memories, lengths 1..9, both phases:',cases)

def gates():
    counts=[]
    for i,j in product(range(2),repeat=2):
        u='a'+L[i]+R[j]
        w=expand(u)
        counts.append(Counter(w))
        t,h,f,_=replay(w,300)
        assert f=='a' and len(h)==1 and h[0][1]==1-i*j
        print('NAND',i,j,'length',len(w),'report',h,'halt',t,f)
    assert all(c==counts[0] for c in counts)
    assert Counter(expand(TRUE))==Counter(expand(FALSE))
    for i,j in product(range(2),repeat=2):
        u=U[i]+V[j]
        w=expand(u)
        v=FALSE if i*j else TRUE
        assert literal_pair(w,True)==expand(v) and macro(u)==v
        if not i*j:
            t,h,f,_=replay(w,300)
            assert f=='a' and len(h)==1 and h[0][1]==1
            print('Branch',i,j,'length',len(w),'report',h,'halt',t,f)
        else:
            assert literal_pair(expand(v),True)==w
            z=w
            t=0
            for _ in range(4):
                for _ in range((len(z)+1)//2):
                    z=step(z)
                    t+=1
            assert z==w
            print('Branch',i,j,'exact silent return after',t,'steps')

def branch(i,j,h):
    assert h>=2
    left=('a'*10+'D'+'a'*(4*h-4),'aaa')
    right=('aD'+'a'*(2*h-1),'a'*(2*h-1)+'Da')
    return left[i]+right[j]

def synchronized():
    for h,i,j in product(range(2,101),range(2),range(2)):
        w=branch(i,j,h)
        v=('a'*(3*h+2)+'DCaaa' if i*j else 'aaaaaDC'+'a'*(3*h))
        assert macro(w)==v and literal_pair(expand(w),True)==expand(v)
        if h==3:assert w==U[i]+V[j]
        if h==5:
            # Four sweeps from the initial word. Same word length and
            # same terminal time from this point for both answers.
            z='a'*(5+6*i*j)+'D'+'a'*(7-6*i*j)
            assert literal_pair(expand(v),True)==expand(z)
            assert decode(expand(z))==1-i*j and macro(z)=='a'*8
            t,hits,last,_=replay(expand(w),500)
            assert last=='a' and hits==[(t-30,1-i*j)]
            print('Synchronized NAND',i,j,'report',hits,'halt',t,last)
    print('396 parametric branch transitions checked')

def masked():
    for i,j,k in product(range(2),repeat=3):
        u=branch(i,j,5)+('' if k else 'aDaCDaaD')
        v=macro(u)
        assert v.startswith(macro(branch(i,j,5)))
        t,hits,last,_=replay(expand(u),1000)
        assert last=='a' and len(hits)==1 and hits[0][1]==k*(1-i*j)
        print('Masked NAND',i,j,k,'report',hits,'halt',t,last)

def selectable():
    for control,tail in enumerate(('DDCCD','aaCDaDa','aCaCDaDa')):
        for i,j in product(range(2),repeat=2):
            u=branch(i,j,13)+tail
            assert macro(u).startswith(macro(branch(i,j,13)))
            t,hits,last,_=replay(expand(u),1000)
            assert last=='a' and len(hits)==1 and hits[0][1]==(0,1-i*j,1)[control]
            print('Select',tail,i,j,'report',hits,'halt',t,last)

def classification():
    # Independent bounded falsification of the classification, by free
    # enumeration over tokens up to length 11, starting with a.
    # Exclude the terminal a and runs that reach it during the first pair.
    seen=set()
    count=0
    for size in range(1,11):
        for rest in product('aCD',repeat=size):
            u='a'+''.join(rest)
            v=macro(u)
            if v!='a' and macro(v)==u:seen.add(u)
            count+=1
    target={memory(bits,p) for n in range(1,3)
            for bits in product(range(2),repeat=n) for p in range(2)
            if len(memory(bits,p))<=11}
    # Every cell uses at least 9 tokens in either phase.
    assert seen==target,(seen,target)
    print('Two-pair returns through 11 tokens:',sorted(seen),'tested',count)

def search():
    # Search for a common token length for the two NAND slots. Limit
    # the number of pairs, truncate large states and verify hits literally.
    from functools import lru_cache
    from collections import defaultdict
    @lru_cache(None)
    def result(w):
        for _ in range(30):
            if len(w)>400 or ('D' not in w and 'C' not in w):return None
            z=decode(expand(w))
            if z is not None:return z
            w=macro(w)
    for k in range(3,6):
        groups=defaultdict(list)
        for word in product('aCD',repeat=k):
            w=''.join(word)
            groups[w.count('a'),w.count('D')].append(w)
        for h in range(1,7):
            for a in groups.values():
                if len(a)<2:continue
                for b in groups.values():
                    if len(b)<2:continue
                    m={x:{y:result('a'*h+x+y) for y in b} for x in a}
                    for x,u in product(a,repeat=2):
                        pos=[y for y in b if m[x][y]==1 and m[u][y]==1]
                        neg=[y for y in b if m[x][y]==1 and m[u][y]==0]
                        if pos and neg:
                            assert (h,(x,u),(pos[0],neg[0]))==(1,L,R)
                            print('Recovered NAND slots',h,L,R)
                            return
                result.cache_clear()
    raise AssertionError('no hit')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    search()
    gates()
    synchronized()
    masked()
    selectable()
    storage()
    classification()
