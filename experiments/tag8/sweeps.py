"""Literal word checks using alternating selections, for the small runs."""
from fast import word
from tag8 import decode, sweep
import sys

def run(name):
    w=word(name)
    n=len(w)
    t=0
    reports=[]
    for i in range(60000):
        if len(w)<2:break
        y=decode(w)
        if y is not None:reports.append((t,y))
        assert len(w)<50000000
        w,s=sweep(w)
        t+=s
    assert w=='b' and len(reports)==1
    print(name,n,i,reports,t,w,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for name in sys.argv[1:] or ['one','zero','inc','dec','skip','late']:run(name)
