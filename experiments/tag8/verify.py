from itertools import product
from tag8 import *
from model import check
from fast import examples,tune

def cells():
    assert len(P)==8 and set(P)==set(''.join(P.values()))
    for h,q,p,k in product(*[[0,1]]*4):
        u=F(C+'e'*h,q)
        v=F(u,p)
        s=F(v,k)
        assert len(u)%2==len(v)%2==0
        assert s==('e'*(1+q) if p>k else C+'e'*(q^k))
    for a,b in product([0,1],repeat=2):
        assert F(W,a)==('b' if a else 'bbbbe')
        assert F(F(W,a),b)==W*((1-b) if a else 2)
        for j in range(1,33):
            assert F(F(W*(2*j),a),b)==W*(j if a else 4*j)
    print('Clock 16 and data-pair 128 cases OK')

def guards():
    checks=0
    n=4
    for i,j,delta,x,y in product(range(n),range(n),(-1,0,1),range(3),range(3)):
        if i==j or (x==0 and delta==-1 and y==0):continue
        v=[0]*n
        v[i],v[j]=x,y
        for final in ([False,True] if i==0 and x==0 and y==0 else [False]):
            ch=({u:-1 for u in range(2,n)} if final else {j:delta})
            a,b,m=gate(n,i,ch,final)
            keys=list(m)
            E=[13]+[base(r)+8*v[r] for r,z in keys]
            target=E[:]
            if x==0:
                for k,(r,z) in enumerate(keys):
                    target[1+k]+=8*ch.get(r,0)
                if final:target[0]-=8
            for replica in range(2):
                f=0
                prev=0
                hits=[]
                for t in range(len(a[replica])+2):
                    A=int((a[replica]+'01')[t])
                    B=int((b[replica]+'10')[t])
                    q=[prev]+[A^int((m[r,z]+'00')[t]) for r,z in keys]
                    dif=f
                    for k,J in enumerate(q):
                        E[k]+=sig(J^f)
                        assert E[k]>0,(i,j,t,k)
                        E[k]+=sig(A^f)
                        if E[k]==0:
                            assert (B^f)==0 and k and keys[k-1]==(i,replica)
                            hits.append(t)
                            dif^=1
                        E[k]+=sig(B^f)
                        assert E[k]>0
                    prev=B
                    f=dif
                assert not f and hits==([base(i)-2,base(i)] if x==0 else [])
            assert E==target,(E,target)
            checks+=1
    print(checks,'paired guards with independent sign arithmetic OK')

def clocks():
    # Direct clock recursion versus the predicted folded signs and cut.
    ncase=0
    for N in [16,32,64,128,256]:
        L=N-1
        for d in range(1,N.bit_length()-2):
            r1=1<<(d+1)
            r2=r1//2
            for b in range(5):
                g=[(s**3+17*b*s+3*b)%19%2 for s in range(N)]
                x=[]
                v=g[:]
                for _ in range(L):
                    v=[j^i for j,i in zip(v,v[-1:]+v[:-1])]
                    x.append(v[-1])
                orig=x[:]
                u=g[-1]
                f=0
                for t in range(N):
                    a1=int(t==1 or t==5)
                    a2=int(t==1+r1-r2 or t==5+r1-r2)
                    p=u^(sum(x)%2)
                    assert p==g[t]^f
                    q=u
                    k=p
                    for j in range(L):
                        if j==L-r1:k^=a1
                        if j==L-r2:k^=a2
                        if t%2==0 and j in [L-r1,L-r2]:
                            r=L-j
                            assert q==p^(sum(g[t%r::r])%2)
                        bit=x[j]
                        x[j]=q^k
                        q^=bit
                    u=k
                    f^=a1^a2
                assert x==orig and u==g[-1]
                ncase+=1
    print(ncase,'clock cancellation cases OK')

def source():
    runs=0
    for i in range(4):
        for states,vs,edges,out,answer in [
           (2,[i],[(0,'inc',0,1)],0,i+1),
           (2,[i],[(0,'zero',0,1),(0,'dec',0,1)],0,max(i-1,0)),
           (2,[i,0],[(0,'inc',1,1)],1,1),
           (1,[i],[],0,i)]:
            p=standard(states,vs,edges,out)
            d=p.values[:]
            for _ in range(10000):
                for x,z in p.gates:
                    if d[x]==0:
                        for j,a in z.items():
                            d[j]+=a
                            assert d[j]>=0
                if not d[0]:break
            assert not d[0] and not any(d[2:]) and valuation(d[1]+2)==answer
            runs+=1
    print('Source histories, packing and gates:',runs,'OK')

if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    cells();guards();clocks();source()
    for n,p in examples.items():print(n,'short schedule (before any rotation)',check(p,2,custom=tune(p)))
    for n in ['one','inc','dec','loop']:
        print(n,'general schedule',check(examples[n],2))
    for p in [Program([0,0,0],[(2,{1:1})]),Program([0,0,1],[(0,{2:-1})])]:
        print('auxiliary',p.gates,check(p))
