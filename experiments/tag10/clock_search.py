"""A bounded nine-letter clock synthesis experiment.
Try replacing v in the delay chain with direct emissions by A.
Test only the live clock law and an e-only destructive residue.
"""
from itertools import combinations,product
def entries():
    for j in (3,5,7):
        for loc in combinations(range(j+3),3):
            for bits in product('yz',repeat=j):
                it=iter(bits)
                a=''.join('A' if i in loc else next(it) for i in range(j+3))
                yield a,a.replace('y','Z').replace('z','e').replace('Z','z')

def candidates():
    for n in (3,5,7):
        for d in range(n):
            for ys in combinations([i for i in range(n) if i!=d],2):
                for bits in product('ze',repeat=n-3):
                    it=iter(bits)
                    yield ''.join('d' if j==d else 'y' if j in ys else next(it) for j in range(n))

def main():
    mid=str.maketrans(dict(d='G',y='z',z='e',e=''))
    last=str.maketrans(dict(G='X',z='e',e=''))
    lanes=list(entries())
    nr=0
    for B in candidates():
        nr+=1
        match={}
        for a,raw in lanes:
            v=raw.replace('A',B)
            if v.count('d')!=3 or v[::2].count('d')!=2:continue
            s=v[::2].translate(mid)
            if len(s)%2:continue
            t=v[1::2].translate(mid)
            if len(t)%2:continue
            s0,s1=s[::2].translate(last),s[1::2].translate(last)
            t0,t1=t[::2].translate(last),t[1::2].translate(last)
            if 'X' in t0 or not all(x.startswith('X') and x.count('X')==1 for x in (s0,s1,t1)):continue
            q=(len(s0)-1)%2
            if q==(len(s1)-1)%2 and q==len(t1)%2:
                match[q]=a
                if len(match)==2:
                    print('relaxed match (widths may need extra e padding)',B,match)
                    return
    print(nr,'A productions x',len(lanes),'possible individual lanes')
    print('No production has both required live responses in this bounded template.')
if __name__=='__main__':main()
