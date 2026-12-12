"""Forward exact rational LDL verification of the weighted potential-vorticity bound."""
# version 0.10 - Check finite cosine weights with an exact rational LDL test and a diagonal-dominance tail.
import json
from fractions import Fraction as Q


def envelope(j):
    return Q(1) if j == 1 else Q(51, 5*(1+9*j*j))


def p_matrix(i, j, weights):
    value = Q(i == j)
    for r, weight in enumerate(weights, 1):
        value -= weight*(int(abs(i-j)==2*r)-int(i+j==2*r))/2
    return value


def test(weights, cut, factor):
    """Prove factor*P >= diag(envelope) on every positive sine index."""
    bandwidth = 2*len(weights)
    if cut <= bandwidth or factor*(1-sum(weights)) <= envelope(cut+1):
        return None
    smallest = None
    for parity in (1,2):
        indices = list(range(parity,cut+1,2))
        low = []
        for i in indices:
            row = [factor*p_matrix(i,j,weights) for j in indices]
            # Young's inequality charges both sides of every edge through the cutoff.
            charge = sum(abs(p_matrix(i,j,weights)) for j in range(cut+1,cut+bandwidth+1))
            row[indices.index(i)] -= envelope(i)+factor*charge
            low.append(row)
        for j in range(len(indices)):
            pivot = low[j][j]
            if pivot <= 0:
                return None
            smallest = pivot if smallest is None else min(pivot,smallest)
            for i in range(j+1,len(indices)):
                if not low[i][j]:
                    continue
                multiplier = low[i][j]/pivot
                for h in range(j+1,i+1):
                    low[i][h] -= multiplier*low[h][j]
    return smallest


def main():
    cut = 40
    results = []
    for degree in (1,2,3,4,6,8):
        # The finite Fourier series of (pi/2) sin(pi*x) has exact rational coefficients.
        weights = [Q(2,4*r*r-1) for r in range(1,degree+1)]
        lo, hi = 8000, 10000
        if test(weights,cut,Q(hi,10000)) is None:
            continue
        while hi-lo > 1:
            mid = (hi+lo)//2
            if test(weights,cut,Q(mid,10000)) is None:
                lo = mid
            else:
                hi = mid
        factor = Q(hi,10000)
        pivot = test(weights,cut,factor)
        results.append(dict(degree=degree, sine_cutoff=cut, coefficients=list(map(str,weights)),
                            certified_factor=str(factor), decimal=float(factor), minimum_weight=str(1-sum(weights)),
                            min_low_pivot_lower_1e9=int(pivot*10**9),
                            tail_margin=str(factor*(1-sum(weights))-envelope(cut+1))))
    if not results:
        raise ArithmeticError("No certified profiles")
    print(json.dumps(results,indent=2))


if __name__=="__main__":
    main()
