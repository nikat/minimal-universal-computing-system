"""Tag8 research draft. Python 3.10+. Pure queue operations first."""
from dataclasses import dataclass
from collections import deque
P=dict(D='zydzz',d='G',G='DDDzDDyDezey',y='z',z='e',e='',
       a='b',b='aeaeaeaeza')
C,W=P['G'],P['b']
HIDDEN=frozenset('dGb')
TRANS=str.maketrans(P)
MARK=(W*4)[1:]+'D'

def step(w):
    return w[2:]+P[w[0]] if len(w)>=2 else None

def F(w,i):
    return w[i::2].translate(TRANS)

def sweep(w):
    assert len(w)>=2 and (len(w)%2==0 or any(P[c] for c in w[:-1:2]))
    return F(w,0)[len(w)%2:], (len(w)+1)//2

def valuation(n):
    assert n>0
    return (n&-n).bit_length()-1

def decode(w):
    if not w.startswith(MARK) or any(c in HIDDEN for c in w): return None
    gs=[]
    n=0
    for c in w[len(MARK):]:
        if c=='a': n+=1
        elif c=='D' and n:
            gs.append(n)
            n=0
    if len(gs)<4 or len(gs)%2 or gs[0]!=gs[1] or any(x!=10 for x in gs[2:]):
        return None
    e=(gs[0]//5).bit_length()-1
    if e<7 or (e-7)%8 or gs[0]!=5<<e:return None
    return valuation((e-7)//8+2)

def literal(w,limit):
    q=deque(w)
    h=sum(c in HIDDEN for c in w)
    changes={c:sum(x in HIDDEN for x in P[c])-int(c in HIDDEN) for c in P}
    hits=[]
    for t in range(limit+1):
        if not h and len(q)>=len(MARK) and all(q[i]==c for i,c in enumerate(MARK)):
            y=decode(''.join(q))
            if y!=None:hits.append((t,y))
        if len(q)<2 or t==limit:return ''.join(q),t,hits
        x,y=q.popleft(),q.popleft()
        q.extend(P[x])
        h+=changes[x]-(y in HIDDEN)

def comp(s):
    return s.translate(str.maketrans('01','10'))
def arch(pre,core):
    return pre+core+comp(pre[::-1])
def xor(s,t):
    assert len(s)==len(t)
    return ''.join(str(int(x!=y)) for x,y in zip(s,t))
def fold(rows):
    r='0'*len(rows[0])
    for v in rows:r=xor(r,v)
    return r
def sig(x):
    return 1-2*int(x)
def base(i):
    return 6 if i<2 else 14

# Logical register indices are Q=0, H=1, auxiliaries >=2.
# In the queue H comes first and Q last. The two copies are X then Y.
def order(n):
    return [1]+list(range(2,n))+[0]

def gate(n,i,changes,final=False):
    assert 0<=i<n and i not in changes
    assert all(0<=j<n and v in (-1,0,1) for j,v in changes.items())
    h=base(i)-2
    c='1100' if final else '1001'
    a=[arch('01'*(h//2),c),arch('1'*h,c)]
    masks={}
    for j in range(n):
        for z in (0,1):
            m=('10'*(h//2) if z==0 else '0'*h) if j==i else '0011'*(h//4)
            row='1100' if i==j else {-1:'1001',0:'0011',1:'0110'}[changes.get(j,0)]
            masks[j,z]=m+xor(row,c)+m[::-1]
    return a,list(map(comp,a)),masks

def terminal(n):
    a=arch('00000','10')
    b=arch('11111','10')
    return [a],[b],{(j,z):xor(a,arch('01010' if j==1 else '11111','10'))
                     for j in range(n) for z in (0,1)}

def dyadic(x):
    return 1<<(x-1).bit_length()

def distribute(N,starts,active,masks,keys,periods,filler,combine):
    """At one residue in the score, write prescribed folds by changing
    a single unoccupied child per node, from the leaves up."""
    rows=[filler]*N
    for t,s in zip(starts,active):rows[t]=s
    child=N
    for k in keys:
        width=periods[k]
        for u in sorted({s%width for s in starts}):
            fs=rows[u::width]
            actual=fold(fs)
            target=masks[k]
            if actual!=target:
                forbidden={s%child for s in starts}
                v=next(j for j in range(u,child,width) if j not in forbidden)
                rows[v]=combine(rows[v],actual,target)
        child=width
    for k in keys:
        for s in starts:assert fold(rows[s%periods[k]::periods[k]])==masks[k]
    return rows

def score_rows(n,i,changes,kind,keys,periods,N):
    if kind=='end':
        a,b,m=terminal(n)
        starts=[0]
        filler=arch('01010','10')
    else:
        a,b,m=gate(n,i,changes,kind=='last')
        starts=[0,periods[i,0]-periods[i,1]]
        filler=arch('01'*((base(i)-2)//2),'1001')
    ar=distribute(N,starts,a,m,keys,periods,filler,
                  lambda s,x,y:xor(s,xor(x,y)))
    br=list(map(comp,ar))
    for s,v in zip(starts,b):br[s]=v
    if kind=='end':
        # Adjust the B sign at the first central pair (index 5).
        bs=distribute(N,starts,['1'],{k:str(k[1]) for k in keys},
                      keys,periods,'0',lambda s,x,y:y if x==s else comp(s))
        for u,x in enumerate(bs):
            br[u]=br[u][:5]+x+comp(x)+br[u][7:]
        assert br[0]==b[0]
    return starts,ar,br

@dataclass
class Program:
    values:list
    gates:list
    def __post_init__(self):
        assert len(self.values)>=2 and all(isinstance(v,int) and v>=0 for v in self.values)

    def schedule(self):
        n=len(self.values)
        keys=[(j,z) for j in order(n) for z in range(2)]
        periods={}
        d=1
        for j in reversed(order(n)):
            periods[j,1]=d
            periods[j,0]=4*d
            d*=8
        rows=[(i,ch,'gate') for i,ch in self.gates]
        rows.extend([(0,{j:-1 for j in range(2,n)},'last'),(0,{},'end')])
        slots=dyadic(len(rows))
        N=d*slots
        # Leave each gate a different residue. Successive active gates are
        # separated in block time, including the two guards of each test.
        width=64
        T=width*slots*N
        a=bytearray([0,1])*(T//2)
        b=bytearray([1,0])*(T//2)
        marks=[]
        for k,(i,ch,kind) in enumerate(rows):
            starts,ar,br=score_rows(n,i,ch,kind,keys,periods,N)
            shift=k*d
            for u,(s,t) in enumerate(zip(ar,br)):
                length=len(s)
                origin=width*(k+slots*((u+shift)%N))
                a0=origin+16
                a[a0:a0+length]=map(int,s)
                b[a0:a0+length]=map(int,t)
                if u in starts:
                    marks.append((a0,kind,i,u,length))
                else:
                    lift=16
                    b[a0-lift:a0]=bytes(lift)
                    b[a0+length:a0+length+lift]=bytes([1])*lift
        g=bytearray(2*T)
        g[::2]=a
        g[1::2]=b
        assert g[-1]==0
        r=[periods[k]*slots*width for k in keys]
        return r,g,sorted(marks)

    def initial(self):
        # Normalised K+sigma(previous B) is 14 at gate boundaries.
        return [13]+[base(j)+8*self.values[j] for j in order(len(self.values)) for z in (0,1)]

    def encode(self):
        r,g,_=self.schedule()
        return encode_word(g,r,self.initial())

def encode_word(g,r,E):
    L=len(g)-1
    x=g[::-1]
    k=1
    while k<=L:
        for i in range(len(g)):
            if i&k:x[i]^=x[i-k]
        k*=2
    data={L-2*s:e for s,e in zip(r,E[1:])}
    v=[W*(1<<E[0])]
    for i in range(1,L+1):
        v.append(C+'e'*x[i])
        if i in data:v.append(W*(1<<data[i]))
    return ''.join(v)[g[-1]:]
def _lower(states, values, edges, output):
    """Compile a reversible machine. States are 0..states-1, entry 0, halt last.
    Edges (src, op, reg, dst) with op inc, dec, zero, pos, nop.
    No edge into entry or out of halt. Both directions deterministic.
    Require progress on reachable nonterminal configurations.
    """
    m=len(values)
    assert 0<=output<m and states>=1
    order=[output]+[j for j in range(m) if j!=output]
    q=lambda j:m+j
    latch=lambda i:m+states+i
    const=m+states+len(edges)
    initial=[values[j] for j in order]+[0]+[1]*(states-1+len(edges))+[0]
    first,act,last=[],[],[]
    for i,(s,op,reg,t) in enumerate(edges):
        assert 0<=s<states-1 and 0<t<states and op in ('inc','dec','pos','zero','nop')
        a=order.index(reg) if op!='nop' else None
        def select(flag,o,amount):
            cond = [(a,1)] if o in ('dec','pos') else [(const,1),(a,-1)] if o=='zero' else []
            return ([(k,{flag:b}) for k,b in cond]+[(flag,{latch(i):amount})]+
                    [(k,{flag:-b}) for k,b in reversed(cond)])
        first.extend(select(q(s),op,-1))
        changes={q(s):1,q(t):-1} if s!=t else {}
        if op in ('inc','dec'):
            changes[a]=1 if op=='inc' else -1
        act.append((latch(i),changes))
        last.extend(select(q(t),{'inc':'dec','dec':'inc'}.get(op,op),1))
    # At the terminal state all nonterminal state flags and latches
    # are 1. Subtract those known constants on Q=0.
    Q=q(states-1)
    clear={j:-1 for j in range(m,const) if j!=Q}
    perm=[Q]+[j for j in range(len(initial)) if j!=Q]
    invpos={v:k for k,v in enumerate(perm)}
    data=[initial[j] for j in perm]
    if len(data)%2:
        data.append(0)
    return Program(data,[(invpos[i],{invpos[j]:a for j,a in z.items()})
                         for i,z in first+act+last+[(Q,clear)]])

def history(states,values,edges,output):
    """History transformation. Source must be deterministic with total nonhalting
    states, fresh entry and terminal halt. See the paper for the invariant.
    """
    h=len(edges)
    H,R=len(values),len(values)+1
    names={('base',0):0}
    moves=[]
    for i,(s,op,a,t) in enumerate(edges):
        assert 0<=s<states-1 and 0<t<states
        assert op=='nop' or 0<=a<len(values)
        u,v,w,z=((name,i) for name in ['enter','drain','add','back'])
        moves.extend([(('base',s),op,a,u), (u,'zero',R,v),
                      (v,'dec',H,w),(w,'inc',R,z),(z,'pos',R,v),
                      (v,'zero',H,('chain',t,i))])
    for t in sorted({edge[3] for edge in edges}):
        for j in range(h+1):
            mid=('half',t,j)
            moves.extend([(('chain',t,j),'inc',H,mid),
                          (mid,'pos',H,('chain',t,j+1))])
        end=('chain',t,h+1)
        moves.extend([(end,'dec',R,('again',t)),(('again',t),'pos',H,('chain',t,0)),
                      (end,'zero',R,('base',t))])
    terminal=('base',states-1)
    for s,_,_,t in moves:
        for k in (s,t):
            if k!=terminal:
                names.setdefault(k,len(names))
    names.setdefault(terminal,len(names))
    return (len(names),list(values)+[0,0],[(names[s],op,a,names[t]) for s,op,a,t in moves],output)

def pack(states,values,edges,output):
    """The last two registers from history() are H (log), R (empty).
    Absorb every original register into H, taking the output last.
    """
    H,R=len(values)-2,len(values)-1
    moves=list(edges)
    entry=states-1
    count=states
    def fresh():
        nonlocal count
        a=count
        count+=1
        return a
    for B in [i for i in range(H) if i!=output]+[output]:
        c0,c1,c2,mid0,mid1,back,repeat=[fresh() for _ in range(7)]
        for src,dst in [(entry,c1),(repeat,c0)]:
            loop,inc,again=[fresh() for _ in range(3)]
            moves.extend([(src,'zero',R,loop),(loop,'dec',H,inc),
                          (inc,'inc',R,again),(again,'pos',R,loop),
                          (loop,'zero',H,dst)])
        entry=fresh()
        moves.extend([(c0,'inc',H,mid0),(mid0,'pos',H,c1),
                      (c1,'inc',H,mid1),(mid1,'pos',H,c2),
                      (c2,'dec',R,back),(back,'pos',H,c0)])
        test=fresh()
        moves.extend([(c2,'zero',R,test),(test,'dec',B,repeat),
                      (test,'zero',B,entry)])
    # Put the new terminal last.
    def idx(k):
        return count-1 if k==entry else entry if k==count-1 else k
    return count,values,[(idx(s),o,r,idx(t)) for s,o,r,t in moves],H

def standard(states,values,edges,output):
    """Return a finite gate program for a deterministic machine with
    fresh start 0 and terminal states-1. Materializing its input queue
    with .encode() can require prohibitive space.
    """
    return _lower(*pack(*history(states,values,edges,output)))
