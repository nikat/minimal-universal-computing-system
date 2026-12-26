"""Two attempts at eight letters. No claim of unrestricted exclusion."""
from itertools import product
from tag9 import P, W, C, F

def partitions(prefix,n):
    if len(prefix)==n:
        yield prefix
        return
    for v in range(max(prefix)+2):
        yield from partitions(prefix+(v,),n)

def merge():
    # For each class allow the mapped production of any member.
    alphabet='AdGvyzeab'
    tests=[]
    for q,p,k in product(range(2),repeat=3):
        tests.append((C,(q,p,k),F(F(F(C,q),p),k)))
    for q,p in product(range(2),repeat=2):
        for w in [W,2*W]:
            tests.append((w,(q,p),F(F(w,q),p)))
    for q in (0,1):
        tests.append((W,(q,),F(W,q)))
    assignments=0
    count=[0]*9
    hits=[]
    for part in partitions((0,),9):
        n=max(part)+1
        if n==9:continue
        count[n]+=1
        tr=str.maketrans(dict(zip(alphabet,map(str,part))))
        options=[set() for _ in range(n)]
        for c,i in zip(alphabet,part):
            options[i].add(P[c].translate(tr))
        options[part[alphabet.index('e')]]={''}
        io=[(s.translate(tr),path,t.translate(tr)) for s,path,t in tests]
        for prod in product(*map(sorted,options)):
            assignments+=1
            trans=str.maketrans({str(i):s for i,s in enumerate(prod)})
            for word,bits,target in io:
                for bit in bits:word=word[bit::2].translate(trans)
                if word!=target:break
            else:hits.append((part,prod))
    print('Partitions by size 1..8:',count[1:])
    print('Mapped choices (empty rule retained):',assignments,
          'tests',len(tests),'matches',len(hits))
    if hits:print(hits[:2])

def alternate():
    tab=str.maketrans({'D':'zydzz','d':'G','G':'DDDzDDyDezey',
                       'y':'z','z':'e','e':'','a':'b','b':W})
    for q,p,k in product(range(2),repeat=3):
        s='DDDzDDyDezey'
        for lane in (q,p,k):
            s=s[lane::2].translate(tab)
        assert s==('e'*(q+1) if p>k else 'DDDzDDyDezey'+'e'*(q^k))
    print('Eight-letter D variant: all 8 clock images OK')
    # Linear difference of two live executions with a discrepancy in
    # whether the third lane toggles after the first J clocks.
    def update(x,u,J,a):
        p=u^(sum(x)%2)
        q=u
        y=[]
        for j,h in enumerate(x):
            y.append(q^p^(a if j>=J else 0))
            q^=h
        return y,p^a
    trials=0
    for L in range(1,34):
        for J in range(L+1):
            x,u=update([0]*L,0,J,1)
            for delay in range(1,129):
                y,v=update(x,u,J,1)
                reset=not (v or any(y))
                if J<L:assert reset==(delay%(1<<L.bit_length())==0)
                else:assert reset
                trials+=1
                x,u=update(x,u,J,0)
    print('Two-pulse reset cases:',trials,'OK')

if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    alternate()
    merge()
