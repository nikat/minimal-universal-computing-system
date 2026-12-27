"""A three-rule multiplier found by inspecting the four-symbol scan."""
from collections import deque
from itertools import product
import re
P=dict(b='b',c='cd',d='cbdb')
C=P['c']
D=P['d']
PATTERN=re.compile('b(?:(?:cbdb)+bb)+')

def encode(k,n):
    assert k>0 and n>0
    return 'b'*(3<<k)+D*n

def decode(w):
    return w.count('d') if PATTERN.fullmatch(w) else None

def expected(k,n):
    report=3*((1<<k)-1)+n*(k*(k-1)//2+2*k)+2+n*(k+2)
    terminal=report+2*(2*k+1)*n
    return report,terminal

def replay(k,n):
    q=deque(encode(k,n))
    t=0
    outputs=[]
    peak=len(q)
    while True:
        # Necessary prefix and suffix conditions only, with no trace state.
        if len(q)>=7 and q[0]=='b' and q[1]=='c' and q[2]=='b' and q[-2]=='b':
            y=decode(''.join(q))
            if y is not None:
                outputs.append((t,y))
                assert ''.join(q)=='b'+(D*k+'bb')*n
        if len(q)<2:break
        if t>=expected(k,n)[1]+1:raise AssertionError('over budget')
        x=q.popleft()
        q.popleft()
        q.extend(P[x])
        t+=1
        peak=max(peak,len(q))
    report,terminal=expected(k,n)
    assert outputs==[(report,k*n)] and t==terminal and ''.join(q)=='b'
    return outputs[0],t,peak

def program(bits):
    """Construct a prefix that presents the requested sweep lanes to D.
    Exactly one lift of the prefix length modulo 2^(t+1) works at step t.
    """
    z=0
    n=1
    # Conceptual suffix includes all b's arising in it.
    suffix=D
    A=0
    for bit in bits:
        assert bit in (0,1)
        if ((z+A)//n)%2!=bit:z+=n
        cut=bit^(len(suffix)%2)
        suffix=''.join(P[x] for x in suffix[bit::2])
        A+=n*(bit-2*cut)
        n*=2
        assert (z+A)%n==0
    return z+3*n

def test_program(bits):
    N=program(bits)
    u=D
    w='b'*N+u
    for bit in bits:
        assert N>=2 and (N%2)==bit and w=='b'*N+u
        cut=len(w)%2
        w=''.join(P[x] for x in w[::2])[cut:]
        u=''.join(P[x] for x in u[bit::2])
        N=(N+1)//2-cut
        assert w=='b'*N+u

def check():
    rows=0
    for k,n in product(range(1,11),range(1,31)):
        replay(k,n)
        rows+=1
    print(rows,'literal multiplications, decoder checked at every step')
    for k,n in [(1,1),(3,7),(8,13),(14,301),(18,123)]:
        (t,v),halt,pk=replay(k,n)
        print(k,n,'value',v,'report',t,'halt',halt,'final b peak',pk)
    for i in range(10):
        for bits in product(range(2),repeat=i):test_program(bits)
    print('1023 programmed lane sequences checked, including the empty one')
    for m in range(100):
        s=C*m+D
        assert ''.join(P[x] for x in s[::2])==C+s
        assert ''.join(P[x] for x in s[1::2])==D*m+'bb'
    print('100 increment and copy identities checked')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    check()
