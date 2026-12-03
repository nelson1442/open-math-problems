"""Exact reachable configurations, not stochastic simulations."""
from itertools import combinations
import sys

def enumerate_states(n):
    if n < 1 or n % 2 == 0: raise ValueError("positive odd size required")
    initial=(0,)*n
    pending=[initial]
    seen={initial}
    finals=set()
    while pending:
        state=pending.pop()
        groups={}
        for chip,position in enumerate(state):
            groups.setdefault(position,[]).append(chip)
        if len(groups)==n:
            finals.add(state)
            continue
        for chips in groups.values():
            for i,j in combinations(chips,2):
                s=list(state)
                s[i]-=1
                s[j]+=1
                successor=tuple(s)
                if successor not in seen:
                    seen.add(successor)
                    pending.append(successor)
    m=n//2
    assert all(set(s)==set(range(-m,m+1)) for s in finals)
    maxinv=max(sum(s[i]>s[j] for i,j in combinations(range(n),2)) for s in finals)
    return len(seen),len(finals),maxinv

if __name__=="__main__":
    for n in map(int,sys.argv[1:] or ["3","5","7"]):
        print(n,*enumerate_states(n))
