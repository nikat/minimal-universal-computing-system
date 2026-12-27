"""A clock-free seven-letter 2-tag experiment. No universality claim."""
from collections import deque
from itertools import product

P=dict(a='bc',b='a',c='aaa',d='ef',e='dd',f='gg',g='faea')
T=str.maketrans(P)
C='ef'
D='faea'
HIDDEN=set('bcdg')

def expand(s):
    return s.replace('C',C).replace('D',D)

def step(w):
    return w[2:]+P[w[0]] if len(w)>1 else None

def sweep(w):
    assert len(w)>=2
    return w[::2].translate(T)[len(w)%2:]

def macro(u):
    """Token form, on words beginning with a. This is analysis only."""
    assert u.startswith('a') and u!='a'
    parity=u.count('a')%2
    chunk='aaa' if parity else 'a'
    q=0
    out=[]
    for v in u:
        if v=='a':
            if not q:out.append(chunk)
            q^=1
        elif v=='C':out.append('D' if q else 'C')
        else:
            assert v=='D'
            out.append(2*chunk if q else 'DC')
    return ''.join(out)[parity:]

def power(n):
    return n>0 and n&(n-1)==0

def encode(k,n):
    assert k>=1 and n>=1
    M=max(4,1<<n.bit_length())
    K=1<<(k+1).bit_length()
    extra=M*(K-1-k)
    return 'a'*(1<<k)+D*n+'a'*(8<<k)+D*(M-n)+C*extra+'a'*((4*M-9)<<k)

def decode(w):
    # Only a single current word is examined. Generic exit marker.
    if any(c in HIDDEN for c in w):return None
    u=w.replace(D,'D')
    if not u.startswith('a') or 'D' not in u or set(u)-set('aD'):return None
    entries=u.split('D')
    if len(entries[0])%2==0 or any(len(z)%2 for z in entries[1:-1]):return None
    A=u.count('a')
    N=(1+2*(A%2))*((A+1)//2+2*u.count('D'))-A%2
    odd=N//(N&-N)
    if not power(3*odd+1):return None
    if entries[1:]==[''] and A%2:
        return abs(A-26)
    # Count copies before the first six-a separator.
    return u.split('aaaaaa',1)[0].count('D')

def replay(w,limit):
    """Literal deque with an exact negative filter for the decoder."""
    q=deque(w)
    h=sum(x in HIDDEN for x in q)
    hits=[]
    peak=len(w)
    for t in range(limit+1):
        if h==0:
            v=decode(''.join(q))
            if v is not None:hits.append((t,v))
        if len(q)<2 or t==limit:return t,hits,''.join(q),peak
        x=q.popleft()
        y=q.popleft()
        h+=sum(c in HIDDEN for c in P[x])-(x in HIDDEN)-(y in HIDDEN)
        q.extend(P[x])
        peak=max(peak,len(q))

def returning_input(t):
    """Return parameters for a guaranteed halt after t four-sweep returns.
    x can be far too large to materialise. No source simulation is needed.
    """
    assert t>=0
    modulus=3**(t+1)
    j=7
    while pow(2,j,modulus)!=91%modulus:j+=1
    u=((1<<j)-91)//modulus
    return 26+(4**t)*u,u,j
