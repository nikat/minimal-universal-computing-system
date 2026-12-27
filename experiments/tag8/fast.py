from model import *

def fast(p,width=16,ratio=4):
    n=len(p.values)
    keys=[(j,z) for j in order(n) for z in range(2)]
    periods={}
    d=1
    for j in reversed(order(n)):
        periods[j,1]=d
        periods[j,0]=ratio*d
        d*=2*ratio
    rows=[(i,ch,'gate') for i,ch in p.gates]+[(0,{j:-1 for j in range(2,n)},'last'),(0,{},'end')]
    slots=dyadic(len(rows))
    shifts=[0]
    for i,ch,k in rows[:-1]:
        shifts.append(shifts[-1]+periods[i,0]-periods[i,1])
    N=max(d,dyadic(shifts[-1]+1))
    T=width*slots*N
    a=bytearray([0,1])*(T//2)
    b=bytearray([1,0])*(T//2)
    marks=[]
    for k,(i,ch,kind) in enumerate(rows):
        starts,ar,br=score_rows(n,i,ch,kind,keys,periods,N)
        for u,(s,t) in enumerate(zip(ar,br)):
            origin=2+width*(k+slots*((u+shifts[k])%N))
            assert len(s)<=width-2
            a[origin:origin+len(s)]=map(int,s)
            b[origin:origin+len(s)]=map(int,t)
            if u in starts:
                marks.append((origin,kind,i,u,len(s)))
    g=bytearray(2*T)
    g[::2]=a
    g[1::2]=b
    r=[periods[k]*slots*width for k in keys]
    return r,g,sorted(marks)

# Small demonstrations only. Bound all idle slots for both values of K bias.
def tune(p):
    r,g,marks=fast(p)
    F=folds(g,r)
    for st in range(0,len(g)//2,16):
        if any(s==st+2 for s,*_ in marks):continue
        force={7:g[2*(st+7)+1]} if st% (16*dyadic(len(p.gates)+2))==16*(len(p.gates)+1) else {}
        a=g[2*st:2*(st+16):2]
        # DP state is (beta signed sum, previous beta).
        front={(0,0):(0,[])}
        offset=[0 for j in r]
        for i,A in enumerate(a):
            nxt={}
            for j,x in enumerate(F):
                offset[j]+=sig(A^x[2*(st+i)%len(x)])
            for (b,prev),(peak,w) in front.items():
                da=sum(map(sig,a[:i]))
                K=6+da+2*b-sig(prev)
                if min(K+sig(prev),K+sig(prev)+sig(A))<=0:continue
                mid=[6+x+da+b for x in offset]
                if min(mid)<=0 or min(mid)+sig(A)<=0:continue
                for B in ([force[i]] if i in force else [0,1]):
                    if i==15 and B!=0:continue
                    if min(min(mid)+sig(A),K+sig(prev)+sig(A))+sig(B)<=0:continue
                    v=(b+sig(B),B)
                    size=max(peak,max(mid)+max(0,sig(A),sig(A)+sig(B)),
                             8+K+sig(prev)+max(0,sig(A),sig(A)+sig(B)))
                    if v not in nxt or nxt[v][0]>size:nxt[v]=size,w+[B]
            front=nxt
        assert (0,0) in front,(st,a,force)
        g[2*st+1:2*(st+16):2]=front[0,0][1]
    return r,g,marks

examples={'one':Program([0,0],[]),'zero':Program([0,1],[]),
          'inc':Program([0,0],[(0,{1:1})]),
          'dec':Program([1,0],[(1,{0:-1})]),
          'late':Program([1,0],[(1,{0:-1})]),
          'skip':Program([0,1],[(1,{0:1})]),'loop':Program([1,0],[])}

def schedule(name):
    p=examples[name]
    r,g,m=tune(p)
    check(p,2,custom=(r,g,m))
    if name=='late':
        # Start just after the source gate, with Q=1 before its next execution.
        k=2*(m[1][0]+m[1][-1]+2)
        assert g[k-1]==0
        g=g[k:]+g[:k]
    return g,r,p.initial()

def word(name):
    return encode_word(*schedule(name))

if __name__=='__main__':
    import argparse
    from pathlib import Path
    parser=argparse.ArgumentParser()
    parser.add_argument('--schedules',type=Path,
                        help='also write the compact schedules for the Lean encoder')
    args=parser.parse_args()
    rows=[]
    Path('examples').mkdir(exist_ok=True)
    for name in examples:
        g,r,E=schedule(name)
        w=encode_word(g,r,E)
        if args.schedules:
            rows.append(' '.join((name,''.join(map(str,g)),','.join(map(str,r)),','.join(map(str,E)))))
        print(name,len(w),flush=True)
        Path('examples',name+'.txt').write_text(w+'\n')

    if args.schedules:
        args.schedules.write_text('\n'.join(rows)+'\n',encoding='ascii')
