"""A second way to compute the initial clock bits, using subset sums in GF(2).
Checks all small seeds. Then tests the compiler on a reversible machine using
a full period of the sign equations and a literal prefix of its encoded queue.
"""
from tag10 import C, W, P, reversible, sweep, literal
from verify import cases, abstract
from pathlib import Path

def zeta_encode(prog):
    r,g=prog.schedule()
    L=len(g)
    # h_i = (Delta^i g)(-1). The odd binomial coefficients select
    # exactly the submasks of i, by the characteristic-two power identity.
    x=g[::-1]
    d=1
    while d<L:
        for start in range(d,L,2*d):
            for j in range(start,start+d):
                x[j]^=x[j-d]
        d*=2
    x[0]=0  # entry at i=L wraps here, Delta^L=0
    chunks=[]
    offset=0
    for dist,value in zip(r,[1]+prog.values):
        chunks.append(''.join(C+'e'*a for a in x[offset+1:dist]))
        chunks.append(W*(1<<(4*value+2)))
        offset=dist-1
    chunks.append(''.join(C+'e'*a for a in x[offset+1:]))
    chunks.append(C)
    return ''.join(chunks)[g[-1]:]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for name,(prog,_,_) in cases.items():
        assert zeta_encode(prog)==prog.encode()==(Path(__file__).resolve().parent / 'examples' / (name+'.txt')).read_text().strip()
    print('All seven small inputs match the subset-sum encoder.')
    for x in (0,7,45):
        prog=reversible(2,[x],[(0,'inc',0,1)],0)
        assert abstract(prog,2)==x+1
        print('Reversible increment:',x,'->',x+1,'(whole shifted schedule)')
    prog=reversible(2,[0],[(0,'inc',0,1)],0)
    w=zeta_encode(prog)
    r,g=prog.schedule()
    print('Increment(0), counter locations',r,'period',len(g),'queue length',len(w))
    v=w
    total=0
    for _ in range(3):
        v,num=sweep(v)
        total+=num
    assert literal(w,total)==(v,total,[])
    print('The first three sweeps agree with',total,'literal tag steps. No report.')
