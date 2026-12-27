from tag8 import *
def folds(g,r):
    # Fast XOR by cyclic residue classes with Python big integers.
    out=[]
    for R in r:
        step=2*R
        v=int.from_bytes(g,'little')
        w=len(g)*8
        while w>step*8:
            w//=2
            v=(v^(v>>w))&((1<<w)-1)
        out.append(v.to_bytes(step,'little'))
    return out

def check(p,rounds=1,debug=False,custom=None):
    r,g,m=custom or p.schedule()
    T=len(g)//2
    F=folds(g,r)
    E=p.initial()
    reg=p.values[:]
    stop=m[-1][0]+5
    f=0
    high=0
    for period in range(rounds):
        for i,ch in p.gates:
            if reg[i]==0:
                for j,y in ch.items():
                    reg[j]+=y
                    assert reg[j]>=0
        hits=[]
        for t in range(T):
            A=g[2*t]^f
            B=g[2*t+1]^f
            q=[g[2*t-1]^f]+[A^x[(2*t)%len(x)] for x in F]
            high=max(max(E),high)
            if debug and any(s<=t<s+w for s,k,i,u,w in m):
                print(t,E,q,A,B,f)
            if t==stop and reg[0]==0:
                assert not any(reg[2:]) and E==[2]+[7+8*reg[1]]*2+[1]*(len(E)-3),(reg,E)
                assert not f and A==B==1 and all(q)
                assert g[2*t+2]==0
                for j,x in enumerate(F):
                    if j>=2:assert x[(2*t+1)%len(x)]==j%2
                    else:assert x[(2*t+2)%len(x)]==0
                break
            assert E[0]>2 or not (g[2*t-1]^f), (t,E,q,A,B)
            assert min(E)>0
            for j,bit in enumerate(q):
                E[j]+=sig(bit)
                assert E[j]>0,('early',t,E,j,q,A,B)
                E[j]+=sig(A)
                if E[j]==0:
                    assert j>0 and B==0,('hit',t,E,j,q,A,B)
                    hits.append((j,t))
                    f^=1
                E[j]+=sig(B)
        else:
            assert not f and E==Program(reg,[]).initial(),(reg,E)
        if debug:print('hits',hits)
        for j in range(0,len(r),2):
            assert [t+r[j] for u,t in hits if u==j+1]==[t+r[j+1] for u,t in hits if u==j+2],hits
        if reg[0]==0:return period,stop,high,valuation(reg[1]+2)
    return rounds,None,high,None

if __name__=='__main__':
    print(check(Program([0,0],[]),debug=True))
    for p in [Program([1,0],[(1,{0:-1})]),Program([0,0],[(0,{1:1})]),Program([0,0,0],[(2,{1:1})]),Program([1,0],[])]:
        print(check(p))
