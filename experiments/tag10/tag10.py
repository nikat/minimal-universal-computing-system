"""A ten-letter ordinary 2-tag system. All indices are zero based.
The machine is step(w).  Only a finite word is passed to it.
Gate and register-machine encoders are offline. Python 3.10+, no dependencies.
"""
from dataclasses import dataclass
from collections import deque

P = {'A':'dvddevezeyey', 'd':'G', 'G':'AAevevevev',
     'e':'', 'z':'e', 'y':'z', 'v':'y',
     'a':'b', 'b':'t', 't':'aayaaeaeaeyeaeae'}
C, W = P['G'], P['t']
HIDE = frozenset('dGbt')
TRANS = str.maketrans(P)

def step(w):
    return w[2:] + P[w[0]] if len(w) >= 2 else None

def decode(w):
    """Works on a single word of any length. No program parameter."""
    if not w or w[0] != 'A' or any(c in HIDE for c in w):
        return None
    groups = []
    n = 0
    for c in w:
        if c == 'a':
            n += 1
        elif c == 'A' and n:
            groups.append(n)
            if len(groups) == 2:
                break
            n = 0
    if len(groups) == 2 and groups[0] == 8:
        z = groups[1]
        k = z.bit_length()-1
        if k >= 5 and (k-5)%4 == 0 and z == 1 << k:
            return (k-5)//4
    return None

def F(w, u):
    return w[u::2].translate(TRANS)

def sweep(w):
    if len(w) < 2 or (len(w)%2 and not any(P[c] for c in w[:-1:2])):
        raise ValueError('physical sweep incomplete')
    return F(w, 0)[len(w)%2:], (len(w)+1)//2

def literal(w, limit):
    """Deque simulation. Use necessary conditions to skip silent observations."""
    q = deque(w)
    hidden = sum(c in HIDE for c in q)
    inc = {c:sum(a in HIDE for a in s) - (c in HIDE) for c,s in P.items()}
    hits = []
    for i in range(limit+1):
        if q and q[0]=='A' and hidden == 0:
            val = decode(q)
            if val is not None:
                hits.append((i,val))
        if len(q)<2 or i==limit:
            return ''.join(q),i,hits
        x,y = q.popleft(),q.popleft()
        q.extend(P[x])
        hidden += inc[x] - (y in HIDE)

@dataclass
class Program:
    """Registers 0,...,m-1. Register 0 is the output. halt is a distinct index.
    gates are (tested index, {other index: signed unit change}) pairs.
    The gate list is repeated, testing halt==0 at the END of each period.
    Preconditions: no negative register updates on the actual run.
    """
    values: list
    halt: int
    gates: list

    def schedule(self):
        assert len(self.values)>=2 and 0<self.halt<len(self.values)
        assert all(isinstance(x,int) and x>=0 for x in self.values)
        n = len(self.values)+1
        # Counter 0 is the erasure trigger. The output is now counter 1.
        r = [8<<(2*i) for i in range(n)]
        rounds = 1 << len(self.gates).bit_length()
        span = 4*r[-1]
        L = rounds * span
        g = bytearray([0,1])*(L//2)
        rows = [None]*rounds
        for h,(i,changes) in enumerate(self.gates):
            assert 0<=i<n-1 and i not in changes
            assert all(0<=j<n-1 and a in (-1,0,1) for j,a in changes.items())
            rows[h] = (i+1,{j+1:a for j,a in changes.items()})
        rows[-1]=(self.halt+1,{0:-1})
        for h,row in enumerate(rows):
            b = h*span
            for j,c in enumerate([1,1,1,0,0,1,1,0,0,0]):
                g[(b-2+j)%L]=c
            for i,ri in enumerate(r):
                t=b+ri
                # p at the first trigger window is 100110. Else 010101.
                if h==0 and i==0:
                    g[t:t+6]=bytes([1,0,0,1,1,0])
                for j,rj in enumerate(r):
                    if i==j:
                        continue
                    a = row[1].get(j,0) if row is not None and row[0]==i else 0
                    seq = {-1:[1,0,0,1,1,0], 0:[0,1,0,1,1,0], 1:[0,1,0,1,0,1]}[a]
                    # First command of the destructive window needs all increases.
                    assert (h,i)!=(0,0) or seq[0]==0
                    s=(t-rj)%L
                    g[s:s+6]=bytes(seq)
        return r,g

    def encode(self):
        r,g=self.schedule()
        L=len(g)
        counters=dict(zip(r,[1]+self.values))
        # Bit j of mask encodes cyclic time j. Delta = identity XOR rotate-left.
        mask=sum(v<<j for j,v in enumerate(g))
        def diff(x):
            return x ^ (((x << 1) & ((1<<L)-1)) | (x >> (L-1)))
        mask=diff(mask)
        out=[]
        for i in range(1,L+1):
            if i in counters:
                out.append(W*(1 << (2+4*counters[i])))
            nxt=diff(mask)
            out.append(C+'e'*((mask^nxt)&1))
            mask=nxt
        assert mask==0 and g[-1]==1
        return ''.join(out)[1:]

def reversible(states, values, edges, output):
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
    return Program(initial,q(states-1),first+act+last)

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

def standard(states,values,edges,output):
    return reversible(*history(states,values,edges,output))
