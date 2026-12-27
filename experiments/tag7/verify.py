from hybrid import *

def local():
    count=0
    for length in range(1,9):
        for rest in product('aCD',repeat=length):
            u='a'+''.join(rest)
            w=expand(u)
            actual=sweep(sweep(w))
            assert actual==expand(macro(u))
            assert actual.startswith('a')
            count+=1
    print('Two-sweep identity on',count,'token words')

def multiplication():
    count=0
    for k,n in product(range(1,9),range(1,17)):
        w=encode(k,n)
        M=max(4,1<<n.bit_length())
        K=1<<(k+1).bit_length()
        s=M*(K-k-1)
        v=w
        for i in range(k+1):v=sweep(sweep(v))
        target='a'+('aa'+'D'*k)*n+'aaaa'+('aa'+'D'*k)*(M-n)+'D'*s+'a'*(2*M-5)
        assert v==expand(target) and decode(v)==k*n
        assert sweep(sweep(v))=='a'*(2*M*K)
        t,hits,last,peak=replay(w,500000)
        assert last=='a' and hits==[(t-(4*(2*M*K)-2),k*n)],(k,n,t,hits)
        count+=1
        if (k,n) in [(1,1),(3,7),(5,8),(8,13)]:
            print('multiply',k,n,'input',len(w),'reports',hits,'halt',t,'final',last)
    print(count,'literal products checked at every step')

def returns():
    for t in range(8):
        x,u,j=returning_input(t)
        start=x
        assert u>0 and u%2==1
        for _ in range(t):
            assert x%4==2
            x=(3*x+26)//4
        assert x==26+3**t*u and (3*x+13)//2==1<<(j-1)
        print('return family',t,'initial bits',start.bit_length(),'terminal power',j-1)
        if start<100000:
            w='a'*start+D
            steps,hits,last,peak=replay(w,1000000)
            assert last=='a' and len(hits)==1 and hits[0][1]==3**t*u
            print('literal',start,'reports',hits,'halt',steps,'final',last)
    w='a'*26+D
    z=w
    t=0
    for _ in range(4):
        for _ in range((len(z)+1)//2):
            assert decode(z) is None
            z=step(z)
            t+=1
    assert z==w
    print('Exact silent return in',t,'literal steps')
    for x in [2,8,24]:
        w='a'*x+D+'a'*(26-x)
        t,hits,last,peak=replay(w,10000)
        print('permutation',x,'reports',hits,'halt',t,'final',last)
        assert len(hits)==1 and last=='a'
    for i in range(1,501):
        x=4*i+2
        assert macro(macro('a'*x+'D'))=='a'*((3*x+26)//4)+'D'
    print('500 affine return cases')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    local()
    multiplication()
    returns()
