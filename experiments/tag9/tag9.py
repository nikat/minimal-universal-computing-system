"""Tag9. Ordinary 2-tag evaluation. Python 3.10+, standard library.
The physical step and decoder depend only on w. The rest implements the
offline compiler and checks, not an extension of the queue machine.
"""
from collections import deque
from dataclasses import dataclass

P = dict(A='dvddevezeyey',d='G',G='AAevevevev',
         v='y',y='z',z='e',e='',a='b',b='aeaeaeaeza')
C, W = P['G'], P['b']
TRANS = str.maketrans(P)
HIDDEN = frozenset('dGb')

def step(w):
    return w[2:] + P[w[0]] if len(w)>=2 else None

def F(w, u):
    return w[u::2].translate(TRANS)

def sweep(w):
    assert len(w)>=2 and (not len(w)%2 or any(P[x] for x in w[:-1:2]))
    return F(w,0)[len(w)%2:], (len(w)+1)//2

def valuation(u):
    assert u > 0
    return (u & -u).bit_length()-1

def decode(w):
    if not w or w[0]!='A' or any(x in HIDDEN for x in w):
        return None
    groups=[]
    n=0
    for c in w:
        if c=='a':
            n+=1
        elif c=='A' and n:
            groups.append(n)
            n=0
    if (len(groups)<4 or len(groups)%2 or groups[0]!=20
            or any(m!=10 for m in groups[2:])):
        return None
    j=groups[1]//5
    e=j.bit_length()-1
    if e<6 or (e-6)%4 or groups[1]!=5<<e:
        return None
    return valuation((e-6)//4+2)

def literal(w, limit):
    q=deque(w)
    h=sum(c in HIDDEN for c in q)
    delta={c:sum(x in HIDDEN for x in P[c])-int(c in HIDDEN) for c in P}
    reports=[]
    for t in range(limit+1):
        if q and q[0]=='A' and h==0:
            value=decode(q)
            if value is not None:
                reports.append((t,value))
        if len(q)<2 or t==limit:
            return ''.join(q),t,reports
        x,y=q.popleft(),q.popleft()
        q.extend(P[x])
        h+=delta[x]-(y in HIDDEN)

def inv(s):
    return ''.join('10'[int(c)] for c in s[::-1])

def arch(s, core):
    return s+core+inv(s)

def base(i):
    return 6+(i>=2)

def gate(n, tested, changes):
    assert 0<=tested<n and tested not in changes
    assert all(0<=j<n and a in (-1,0,1) for j,a in changes.items())
    h=base(tested)-2
    plain=('01'*h)[:h]
    A=arch(plain,'1001')
    B=A.translate(str.maketrans('01','10'))
    signs=[arch('1'*h,'1100') if i==tested else
           arch(plain,{-1:'1001',0:'0011',1:'0110'}[changes.get(i,0)])
           for i in range(n)]
    return A,B,signs

def final_window(n):
    return ('0100'+'10'+inv('0100'), '1011'+'10'+inv('1011'),
            [arch(s,'10') for s in ['1111','0101']+['0111']*(n-2)])

@dataclass
class Program:
    """Repeat gates on [Q,H,z0,...,z(m-1)]. Gate (i,delta) adds delta
    when register i is zero. Q is zero at termination only, after the list.
    In that case all z's must be zero. Output v2(H+2).
    """
    values: list
    gates: list

    def __post_init__(self):
        assert len(self.values)>=4 and len(self.values)%2==0
        assert all(isinstance(x,int) and x>=0 for x in self.values)

    def panel(self):
        n=len(self.values)
        rows=[gate(n,i,d) for i,d in self.gates]
        rows.append(gate(n,0,{j:-1 for j in range(2,n)}))
        rows.append(final_window(n))
        A=''.join(a for a,b,cols in rows)
        B=''.join(b for a,b,cols in rows)
        signs=[''.join(cols[i] for a,b,cols in rows) for i in range(n)]
        assert all(s.count('1')*2==len(A)==len(s) for s in [A,B]+signs)
        return A,B,signs

    def schedule(self):
        A,B,signs=self.panel()
        M=len(A)
        t=M-6
        lift=8
        gap=1<<(M+lift-1).bit_length()
        d=[gap<<i for i in range(len(signs))]
        T=2*d[-1]
        a=bytearray([0,1])*(T//2)
        b=bytearray([1,0])*(T//2)
        a[:M]=map(int,A)
        b[:M]=map(int,B)
        b[M:M+lift]=bytes(lift)
        b[T-lift:]=bytes([1])*lift
        for i,di in enumerate(d):
            s=T-di
            a[s:s+M]=map(int,signs[i])
            b[s:s+M]=[1-int(v) for v in signs[i]]
            # Put each low singleton on lane one in the B half.
            # Move an existing one to the desired entry by swapping.
            if i==0:
                b[s+t+1],b[s+t]=b[s+t],b[s+t+1]
            if i>=2 and i%2==0:
                b[s+t],b[s+t+1]=b[s+t+1],b[s+t]
        assert b[t+1]==b[t+1-d[0]]==0
        assert all(b[t-d[i]]==(1^(i%2)) for i in range(2,len(d)))
        g=bytearray(2*T)
        g[::2]=a
        g[1::2]=b
        return [2*i for i in d],g

    def encode(self):
        r,g=self.schedule()
        E={pos:base(i)+4*self.values[i] for i,pos in enumerate(r)}
        # x_j(0) = Delta^j g(-1) by the binary subset transform.
        masks=g[::-1]
        stride=1
        while stride<len(masks):
            for i in range(len(masks)):
                if i&stride:
                    masks[i]^=masks[i-stride]
            stride*=2
        masks.append(0)
        parts=[]
        for j in range(1,len(g)+1):
            if j in E:
                parts.append(W*(1<<E[j]))
            parts.append(C+'e'*masks[j])
        assert g[-1]==1
        return ''.join(parts)[g[-1]:]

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
