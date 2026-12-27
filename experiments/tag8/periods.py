"""Four-to-one clock distances, paired live perturbations and longer programmes."""
from tag8 import Program
from model import check
from random import Random

def differences(g, t):
    v=g[:]
    xs=[]
    for _ in range(len(g)-1):
        v=[x^y for x,y in zip(v,v[-1:]+v[:-1])]
        xs.append(v[t])
    return xs

def test(N,r,rng):
    L=N-1
    g=[rng.randrange(2) for _ in range(N)]
    h=3*r
    hits={1:L-4*r,5:L-4*r,1+h:L-r,5+h:L-r}
    assert 5+h<N and len(hits)==4
    for i,t in enumerate(sorted(hits)):
        g[t]=i%2   # force p=0 when a lane changes
    xs=differences(g,-1)
    u=g[-1]
    f=0
    for t in range(N):
        q=u
        p=q^(sum(xs)%2)
        assert p==g[t]^f
        k=p
        for j in range(L):
            if j==hits.get(t):
                assert not p
                k^=1
            if t%2==0 and j in (L-4*r,L-r):
                R=L-j
                assert q==p^(sum(g[t%R::R])%2)
            assert not(p and not k)
            xs[j],q=q^k,q^xs[j]
        assert q==p
        u=k
        f^=t in hits
        if t in (5+h,N-1):
            assert not f and u==g[t] and xs==differences(g,t)

def run():
    rng=Random(8)
    cases=0
    for n in range(5,10):
        for d in range(1,n-2):
            for _ in range(4):
                test(1<<n,1<<d,rng)
                cases+=1
    print('Live 4:1 clocks, verified at recovery and period end:',cases)
    # H=0 enables decrement. The two later gates fire only on termination.
    for q in (1,2,5,11):
        p=Program([q,0],[(1,{0:-1}),(0,{1:1}),(0,{1:1})])
        result=check(p,q)
        assert result[0]==q-1 and result[-1]==2
        print('General schedule Q =',q,'periods =',result[0]+1,'output =',result[-1])
    # This gate increments Q forever, and its two physical copies must agree.
    z=check(Program([0,0],[(1,{0:1})]),7)
    assert z[0]==7 and z[1] is None
    print('Seven complete increasing periods, no report in sign model')

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    run()
