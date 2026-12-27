"""Six-letter family and exact arithmetic dynamics on a^x (ef)^y.
Only the literal step describes a machine transition. The other functions
are mathematical tools for choosing examples and checking the reduction.
"""
def rules(r=5):
    assert r in (3,5)
    return dict(a='bc',b='a',c='a'*r,d='ef',e='d',f='dddd')

def step(w,r=5):
    return None if len(w)<2 else w[2:]+rules(r)[w[0]]

def decode(w):
    if not w.startswith('aaef') or len(w)%2:return None
    n=len(w)//2
    if n&(n-1) or w[2:]!='ef'*(n-1):return None
    return n.bit_length()-2

def macro(x,y,r=5):
    """Requires x >= 1 and y >= 1. Two sweeps of the six rules."""
    assert x>=1 and y>=1 and r in (3,5)
    if x%2:
        return (r*(x+1)//2-1, 2*y)
    return (x//2-y%2,(y+1)//2)

def charge(x,y,r=5):
    """Exact step count for one macro, and length after sweep one."""
    middle=2*((x+1)//2)+(4 if x%2 else 1)*y-x%2
    return ((x+1)//2+y+(middle+1)//2,middle)

def val(y):
    assert y>0
    return (y&-y).bit_length()-1

def decides_three(x,y):
    """Theorem for r=3 on the two-block family, no step cutoff."""
    assert x>=0 and y>0
    while x:
        if x<=(y&-y):return False
        x,y=macro(x,y,3)
    return y&(y-1)==0

def compile_bits(bits,y=1,r=5):
    """Positive representative in [3*2^L,4*2^L) giving these x parities.
    Lift the initial residue, tracking affine numerator A*x+B over 2^t.
    """
    assert y>0 and r in (3,5)
    z=0
    A,B,d=1,0,1
    for b in bits:
        assert b in (0,1)
        if ((A*z+B)//d)%2!=b:z+=d
        if b:
            A,B=r*A,r*B+d*(r-2)
            y*=2
        else:
            B-=2*d*(y%2)
            y=(y+1)//2
        d*=2
    # Use a high multiple to stay strictly positive through the prefix.
    return z+3*d

def orbit(x,y,r=5,limit=1000):
    """Check at most limit macros up to x=0. No cycle or cap is a halt."""
    assert x>=1 and y>=1
    seen=set()
    elapsed=boundary_hits=0
    high=x+2*y
    for t in range(limit+1):
        if not x:
            if y&(y-1):return 'escape',t,boundary_hits,high,None,None
            # y=2^h. Each pair of sweeps costs y+y/2 down to 1.
            # A final literal step maps ef to d.
            return 'halt',t,boundary_hits,high,elapsed+3*(y-1)+1,val(y)
        if (x,y) in seen:return 'repeat',t,boundary_hits,high,None,None
        if t==limit:return 'cap',t,boundary_hits,high,None,None
        seen.add((x,y))
        if x%2==0 and y%2 and x!=2:boundary_hits+=1
        cost,mid=charge(x,y,r)
        x,y=macro(x,y,r)
        high=max(high,mid,x+2*y)
        elapsed+=cost

def lift(x,e,answer,r=5,limit=1000):
    """An offline witness transformation for a KNOWN halting example.
    The required boundary count depends on the trajectory.
    """
    status,_,k,_,_,_=orbit(x,1<<e,r,limit)
    assert status=='halt' and answer>=0
    return (1+((2**(answer+1)-2)<<k))<<e
