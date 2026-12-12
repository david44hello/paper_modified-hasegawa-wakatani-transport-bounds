#!/usr/bin/env python3
"""Independent reverse exact rational replay of the eight-cosine bound.
Version 0.10. Parity-reordered rational Schur elimination with symmetric edge charges.
"""
import hashlib
import json
from fractions import Fraction as F


def main():
    factor, cutoff = F(8283,10000), 40
    terms = {0:F(1), **{2*r:-F(2,4*r*r-1) for r in range(1,9)}}
    def moment(n):
        return terms.get(n,0)/(2 if n else 1) if n in terms else F(0)
    def entry(i,j):
        return factor*(moment(abs(i-j))-moment(i+j))
    def envelope(j):
        return F(1) if j==1 else F(51,5*(1+9*j*j))
    pmin = 1-sum(abs(x) for k,x in terms.items() if k)
    tail = factor*pmin-envelope(cutoff+1)
    if pmin!=F(1,17) or tail<=0:
        raise AssertionError("tail or normalization failed")
    blocks = []
    for first in (1,2):
        ids = list(range(first,cutoff+1,2))
        arr = [[entry(i,j) for j in ids] for i in ids]
        for row,i in enumerate(ids):
            arr[row][row] -= envelope(i)+sum(abs(entry(i,j)) for j in range(cutoff+1,i+17))
        pivots = []
        # Eliminate from the high end, independently of the original pivot ordering.
        while arr:
            diag = arr[-1][-1]
            if diag<=0:
                raise AssertionError(f"nonpositive pivot in parity {first}")
            pivots.append(diag)
            last = arr.pop()
            for i,row in enumerate(arr):
                top = row.pop()
                for j in range(len(row)):
                    row[j] -= top*last[j]/diag
        payload = "\n".join(map(str,pivots)).encode("ascii")
        blocks.append(dict(first=first,count=len(pivots),min_pivot_over_millionth=
                           int(min(pivots)*1000000),pivot_digest=hashlib.sha256(payload).hexdigest()))
    print(json.dumps(dict(status="certified",factor=str(factor),tail_lower=str(tail),blocks=blocks)))


if __name__ == "__main__":
    main()
