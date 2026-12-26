"""Additional guard and clock checks. Run without -O."""
import random
from itertools import product
from tag9 import *
from verify import check_schedule,EXAMPLES
def stress():
    R=random.Random(314159)
    for test in range(150):
        n=R.choice([4,6,8])
        vals=[1,R.randrange(3)]+[R.randrange(4) for _ in range(n-2)]
        shadow=vals[:]
        gates=[]
        for _ in range(R.randrange(1,10)):
            i=R.randrange(1,n)
            z={j:R.randrange(-int(shadow[j]>0 or shadow[i]>0),2)
               for j in range(1,n) if j!=i}
            gates.append((i,z))
            if not shadow[i]:
                for j,v in z.items():shadow[j]+=v
        check_schedule(Program(vals,gates),1)
    print('150 deterministic randomized continuation schedules OK')
def masks():
    for name,p in EXAMPLES.items():
        r,g=p.schedule()
        L=len(g)
        regs=dict(zip(r,p.values))
        # Compute x_i from the original cyclic difference relation.
        row=int(''.join(map(str,g[::-1])),2)
        parts=[]
        for i in range(1,L+1):
            row ^= ((row<<1)&((1<<L)-1)) | (row>>(L-1))
            if i in regs:
                parts.append(W*(1<<(base(r.index(i))+4*regs[i])))
            parts.append(C+'e'*(row>>(L-1)))
        assert row==0 and ''.join(parts)[1:]==p.encode()
    print('All 9 encodings equal cyclic difference construction')
def tails():
    # The first seven e letters are padding at the start of the last descent.
    for n in range(1,9):
        w='e'*7+W*(1<<n)
        v,t,hits=literal(w,100000)
        assert v=='b' and not hits
    print('Eight literal erasure tails OK')
    assert literal('bbb',12)[0:2]==('b',12)
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    masks();tails();stress()
