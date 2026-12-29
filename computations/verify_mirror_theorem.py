#!/usr/bin/env python3
"""Self-contained arithmetic checks for the mirror-symmetric five-point theorem.

Python 3.9+ with the standard library only. No input files. --full also runs an
independent primitive-minor lift to 128 and prints all minor coefficients.
This version adapts the earlier review's interpolation and arithmetic tests.
The mod-32 enumeration and the determinant decomposition are separate checks.
"""
import argparse
from fractions import Fraction as Fr
from itertools import product
from math import gcd, isqrt, prod
from operator import mul


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(row, col):
    return sum(map(mul, row, col))


def integer(x):
    require(int(x) == x, ("nonintegral coefficient", x))
    return int(x)


def solve(left, right):
    """Solve a square nonsingular system with several right hand sides."""
    n = len(left)
    r = [list(map(Fr, list(a) + list(b))) for a, b in zip(left, right)]
    for j in range(n):
        k = next(i for i in range(j, n) if r[i][j])
        r[j], r[k] = r[k], r[j]
        r[j] = [x / r[j][j] for x in r[j]]
        for i in range(n):
            if i != j and r[i][j]:
                r[i] = [x - r[i][j] * y for x, y in zip(r[i], r[j])]
    return [row[n:] for row in r]


def determinant(rows):
    """Numerical determinant via exact Gaussian elimination, including sign."""
    w = [list(map(Fr, row)) for row in rows]
    val = 1
    for j in range(len(w)):
        k = next((i for i in range(j, len(w)) if w[i][j]), None)
        if k is None:
            return 0
        if k != j:
            w[j], w[k] = w[k], w[j]
            val = -val
        val *= w[j][j]
        for i in range(j + 1, len(w)):
            scale = w[i][j] / w[j][j]
            w[i] = [x - scale*y for x, y in zip(w[i], w[j])]
    return integer(val)


def grid_values(A, B):
    """Evaluate the 16 products and the 4 target directions on the ambient plane.
    (3-w) times C^0,C^1,C^2 becomes 3-w,s,5+w on the curve.
    This polynomial representative can be sampled even off the curve.
    """
    w, s, r = A*B, A-B, A+B
    basis = (3-w, s, 5+w)
    products = [A**(i % 2)*B**(j % 2)*basis[i//2 + j//2]
                for i in range(4) for j in range(4)]
    # Independent target parameters k, b, c and the curve relation.
    span = [-s*r, (1+w)*r, -(1-w)*s, s*s-(3-w)*(5+w)]
    require(span[-1] == r*r-(3+w)*(5-w), "curve relations disagree")
    return products + span


def make_matrix():
    # 9 samples determine any bidegree <= (2,2) polynomial.
    grid = list(product((0, 1, -1), repeat=2))
    ij = list(product(range(3), repeat=2))
    data = solve([[A**i * B**j for i, j in ij] for A, B in grid],
                 [grid_values(A, B) for A, B in grid])
    # Determine the four target coefficients from four independent rows.
    # Every remaining row is then a necessary compatibility test.
    piv = [(2, 2), (2, 0), (1, 2), (2, 1)]
    keep = [(0, 0), (0, 2), (1, 1), (1, 0), (0, 1)]
    require(set(keep + piv) == set(ij), "coefficient indexing")
    chosen = [data[ij.index(t)] for t in piv]
    fit = solve([r[16:] for r in chosen], [r[:16] for r in chosen])
    mat = []
    for key in keep:
        row = data[ij.index(key)]
        residual = [integer(x-dot(row[16:], y))
                    for x, y in zip(row[:16], zip(*fit))]
        # coefficients of G in the residual, in order [key]+piv
        weights = solve(list(zip(*(r[16:] for r in chosen))),
                        [[-x] for x in row[16:]])
        print("test", key, "weights", [1]+[integer(u[0]) for u in weights],
              "on", [key]+piv)
        mat.append([tuple(residual[4*i+j] for i in range(4)) for j in range(4)])
    print("M (each entry in the ordered basis a,b',c',d):")
    for row in mat:
        print(*row)
    return mat


def minors_at(mat, v):
    w = [[dot(cell, v) for cell in row] for row in mat]
    return [determinant(w[:i]+w[i+1:]) for i in range(5)]


def simplex(n):
    return [z for z in product(range(5), repeat=n) if sum(z) <= 4]


EXP = [(4-sum(z),)+z for z in simplex(3)]  # homogeneous monomials


def monomials(v):
    return [prod(x**i for x, i in zip(v, e)) for e in EXP]


def quartics(mat, full):
    # Restriction a=1 is injective on homogeneous forms of degree four.
    # Solve at the 35 points of the degree-four simplex. The pivots prove
    # unisolvence. No chart (including a=0) is dropped by rehomogenizing.
    points = [(1,)+z for z in simplex(3)]
    coeff = solve([monomials(v) for v in points],
                  [minors_at(mat, v) for v in points])
    raw = [list(map(integer, col)) for col in zip(*coeff)]
    for v in product((0, 1, -2), repeat=4):
        require([dot(row, monomials(v)) for row in raw] == minors_at(mat, v),
                ("interpolation check", v))
    content = [gcd(*row) for row in raw]
    print("contents:", content, "nonzero terms:", [sum(map(bool, r)) for r in raw])
    forms = [[x//g for x in row] for g, row in zip(content, raw)]
    if full:
        print("exponents (a,b',c',d) followed by the five primitive coefficients")
        for e, cs in zip(EXP, zip(*forms)):
            print("".join(map(str, e)), *cs)
    return raw, forms


def common_zero(forms, v, modulus):
    a, b, c, d = v
    powers = [(1, x, x*x, x**3, x**4) for x in (a, b, c, d)]
    m = [powers[0][i]*powers[1][j]*powers[2][k]*powers[3][l]
         for i, j, k, l in EXP]
    return all(dot(q, m) % modulus == 0 for q in forms)


def lift(forms):
    print("first odd | counts mod 2,4,8,16,32,64,128")
    bits = list(product((0, 1), repeat=4))
    for first in range(4):
        live = [v for v in bits if v[first] and not any(v[:first])
                and common_zero(forms, v, 2)]
        counts = [len(live)]
        steps = [v for v in bits if not v[first]]
        for j in range(1, 7):
            cand = (tuple(x+(y << j) for x, y in zip(v, bit))
                    for v in live for bit in steps)
            live = [v for v in cand if common_zero(forms, v, 2 << j)]
            counts.append(len(live))
        print(first+1, counts)
        require(not live, ("survivor mod 128", live[:1]))


def det4(rows):
    """Exact integer Laplace expansion on the first two rows."""
    u, v, w, z = rows
    def pairs(r, s):
        return [r[i]*s[j]-r[j]*s[i] for i, j in
                ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))]
    a, b, c, d, e, f = pairs(u, v)
    A, B, C, D, E, F = pairs(w, z)
    return a*F-b*E+c*D+d*C-e*B+f*A


def hand_terms(v):
    """Rows and expansion in (26)–(27), checked independently of the lift."""
    a, b, c, d = v
    U, V, W = (a, -5*b, 0, 0), (0, 0, c, 3*d), (b, a, d, c)
    A, B = (-a, 5*b, c, 3*d), W
    C, D = (d, 2*b-c, b, -a-2*d), (2*b+c, d, a+4*d, b-2*c)
    Z = tuple(i-j-k for i, j, k in zip(C, D, B))
    L = det4([U, V, W, Z])
    h0 = det4([C, A, D, B])
    X, Y = a*a+5*b*b, c*c-3*d*d
    P = -(a-b)**2-14*b*b-2*a*d-(5*b+a)*(c-d)
    Q = -(c-d)**2-14*d*d+(a+b)*(c-d)+(4*b-2*a)*d
    require((P, Q) == (5*b*Z[0]+a*Z[1], 3*d*Z[2]-c*Z[3]), ("P,Q", v))
    require(L == P*Y+Q*X, ("Laplace signs", v))
    return L, h0


def parity_certificate(mat, raw, full):
    # Generate (25) from the independently computed matrix, checking
    # coefficient-wise integrality before any evaluation modulo 32.
    mix = ((1, 3, -5, 0, 0), (0, 1, 1, 0, 0),
           (0, 0, 1, 1, 0), (0, 0, 0, 1, 1))
    block = [[tuple(integer(Fr(dot(r, vals), den)) for vals in zip(*col))
              for col in zip(*mat)] for r, den in zip(mix, (8, 1, 1, 4))]
    H = [integer(Fr(8*row[0]+sum(row[1:]), 32)) for row in zip(*raw)]
    if full:
        print("H coefficients (same order):", H)
    # All three expressions are homogeneous quartics. Equality on this
    # unisolvent set is an identity check over the rationals.
    for z in simplex(3):
        v = (1,)+z
        rows = [[dot(cell, v) for cell in row] for row in block]
        h = determinant(rows)
        require(h == det4(rows) == dot(H, monomials(v)) == sum(hand_terms(v)),
                ("polynomial identity", v))

    # Direct enumeration of normalized primitive vectors mod 32. The first
    # odd entry is normalized to 1 by a unit. Earlier entries must be even.
    # This calculation uses neither the paper's case elimination nor a tree.
    by_val = [0]*5
    tested = 0
    for pivot in range(4):
        ranges = [range(0, 32, 2) if i < pivot else
                  (1,) if i == pivot else range(32) for i in range(4)]
        n = 0
        for v in product(*ranges):
            h = det4([[dot(cell, v) for cell in row] for row in block])
            require(h % 32 != 0, ("zero mod 32", v))
            by_val[(h & -h).bit_length()-1] += 1
            L, h0 = hand_terms(v)
            require(h == L+h0, ("determinant decomposition", v))
            a, b, c, d = v
            if sum(v) % 2:
                mod, lres, hres = 2, 0, 1
            elif (a+b) % 2:
                mod, lres, hres = 8, -2*(1+b%2+d%2), 0
            elif (a+c) % 2:
                mod, lres, hres = 8, 0, 4
            else:
                p, q = (a-b)//2, (c-d)//2
                mod, lres, hres = 32, 8*(3-p*p-q*q), 0
            require((L-lres) % mod == 0 and (h0-hres) % mod == 0,
                    ("hand congruences", v, L, h0))
            n += 1
        print("mod 32 chart", pivot+1, "checked", n)
        tested += n
    require(tested*16 == 32**4-16**4, "incomplete charts")
    print("mod 32: normalized", tested, "nonzero determinants", sum(by_val))
    print("v2(H) = 0,1,2,3,4:", by_val)


def descent():
    # Input consists only of the two source equations. Derive quotient models.
    src = {"E": (14, -15), "E2": (-11, 24)}
    curves = dict(src)
    for name, dest, scale in [("E", "E0", 2), ("E2", "E1", 1)]:
        a, b = src[name]
        curves[dest] = (integer(Fr(-2*a, scale**2)),
                        integer(Fr(a*a-4*b, scale**4)))
    print("models (a,b):", curves)
    for name, (a, b) in src.items():
        disc = 16*b*b*(a*a-4*b)
        for p in (7, 11):
            require(disc % p, "bad reduction")
            counts = [sum((y*y-x*(x*x+a*x+b)) % p == 0 for y in range(p))
                      for x in range(p)]
            expected = {("E", 7): 8, ("E", 11): 16,
                        ("E2", 7): 4, ("E2", 11): 12}
            require(1+sum(counts) == expected[name, p], "point count")
            print(name, "disc", disc, "p", p, "points", 1+sum(counts),
                  "affine per x", counts)
    for name, d, m in [("E", -1, 16), ("E0", 2, 9), ("E1", -1, 3),
                       ("E1", 5, 3), ("E1", -5, 16)]:
        a, b = curves[name]
        require(b % d == 0, "invalid square class")
        values = {(d*x**4+a*x*x*y*y+(b//d)*y**4) % m
                  for x, y in product(range(m), repeat=2) if gcd(x, y, m) == 1}
        squares = {z*z % m for z in range(m)}
        print(name, "class", d, "mod", m, "rhs", sorted(values),
              "squares", sorted(squares))
        require(values.isdisjoint(squares), "local obstruction failed")
    for name, pts in {"E": [(0, 0), (1, 0), (-15, 0), (5, 20)],
                      "E2": [(0, 0), (3, 0), (8, 0)],
                      "E0": [(0, 0), (4, 4), (4, -4)], "E1": [(0, 0)]}.items():
        a, b = curves[name]
        for x, y in pts:
            require(y*y == x*(x*x+a*x+b), ("point off curve", name, x, y))


def scalar(t, k, b, c):
    """Construct the eliminant from u^2=A,v^2=B,u+v=1/2."""
    q, R = t*t+b*b, (t-k)**2+c*c
    A, B = Fr(t*t, q), Fr((t-k)**2, R)
    val = integer(16*q*q*R*R*((A-B+Fr(1, 4))**2-A))
    U, V, W = 4*t*t*R, 4*(t-k)**2*q, q*R
    require(val == (U+V-W)**2-4*U*V, "eliminant mismatch")
    return val


def polynomial(values):
    n = len(values)
    return [integer(row[0]) for row in
            solve([[x**j for j in range(n)] for x in range(n)], [[z] for z in values])]


def evaluate(poly, x):
    return sum(c*x**i for i, c in enumerate(poly))


def exact_quotient(f, g):
    r = f.copy()
    q = [0]*(len(f)-len(g)+1)
    for j in reversed(range(len(q))):
        q[j] = integer(Fr(r[j+len(g)-1], g[-1]))
        for i, c in enumerate(g):
            r[i+j] -= c*q[j]
    require(not any(r), ("not a factor", f, g))
    return q


def irreducible(f, p):
    # Trial division by ALL monic candidates, including reducible ones.
    n = len(f)-1
    require(f[-1] % p and p > 1 and all(p % k for k in range(2, isqrt(p)+1)),
            "bad prime for irreducibility test")
    count = 0
    for d in range(1, n//2+1):
        for low in product(range(p), repeat=d):
            r = f.copy()
            for top in range(n, d-1, -1):
                scale = r[top] % p
                for j, c in enumerate(low):
                    r[top-d+j] -= scale*c
            require(any(x % p for x in r[:d]), ("factor mod", p, low+(1,)))
            count += 1
    print("irreducible degree", n, "mod", p, "monic divisors tested", count)


def derivative_bounds(t, b, side):
    # Bounds on one half the derivative, incl. one-sided limits at -1.
    N = 10000
    lo = hi = Fr(side, 2)
    for u in (t, t-8):
        q = u*u+b*b
        a = isqrt(q*N*N)
        ends = [Fr(u*N, a), Fr(u*N, a+1)]
        lo += min(ends)
        hi += max(ends)
    return (lo*N).__floor__(), (hi*N).__ceil__()


def unique_in_interval(f, lo, hi):
    # t=(lo+hi*X)/(1+X), X>0. After clearing (1+X)^n the
    # coefficient signs change exactly once from + to - (ascending).
    # Divide by the highest power with positive coefficient: strictly
    # decreasing on the positive ray and with opposite limiting signs.
    n = len(f)-1
    p = polynomial([sum(c*(lo+hi*x)**i*(1+x)**(n-i)
                        for i, c in enumerate(f)) for x in range(n+1)])
    cut = next(i for i, c in enumerate(p) if c < 0)
    require(cut and all(c > 0 for c in p[:cut]) and
            all(c < 0 for c in p[cut:]), "root isolation")
    print("interval transform ascending", p)


def examples():
    for b in (1, 3, 7, 20):
        pts = [(-1, 0), (0, -b), (8, -b), (8, b), (0, b)]
        areas = []
        for (x, y), (u, v) in zip(pts, pts[1:]+pts[:1]):
            areas += [(u-x)*(Y-y)-(v-y)*(X-x) for X, Y in pts
                      if (X, Y) not in ((x, y), (u, v))]
        require(len(areas) == 15 and min(areas) > 0, "supporting edge")
        f = polynomial([scalar(t, 8, b, b) for t in range(9)])
        require(f[-1] == -15, "degree")
        centered = polynomial([evaluate(f, x+4) for x in range(9)])
        require(not any(centered[1::2]), "not even")
        h = centered[::2]
        for Y in range(5):
            # Two polynomials of degree <=4; five evaluations suffice.
            W = (Y+16+b*b)**2-64*Y
            S = 8*((Y-16)**2+b*b*(Y+16))
            require(evaluate(h, Y) == (S-W)**2-64*(Y-16)**2*W, "formula (25)")
        if b == 1:
            vals = [-evaluate(h, j) % 7 for j in range(7)]
            require([(-c) % 7 for c in h] == [6, 6, 6, 1, 1] and all(vals),
                    "degree eight test")
            print("-f1(Y) values mod 7:", vals)
        if b == 7:
            require(exact_quotient(h, [-125, 3]) == [419627, -55087, -607, -5],
                    "centered sextic cofactor")
        print("b =", b, "min area*2", min(areas), "F ascending", f)
        if b == 20:
            left, right = [derivative_bounds(-1, b, s) for s in (-1, 1)]
            print("focus, left/right x10000", left, right)
            require(left[1] < 0 < right[0] and evaluate(f, -1) != 0, "focus")
            print("selected degree", 1)
            continue
        lo, hi = (0, 1) if b == 1 else (1, 2)
        l, r = [derivative_bounds(t, b, 1) for t in (lo, hi)]
        require(l[1] < 0 < r[0], "derivative sign")
        print("bracket", (lo, hi), "endpoint half-derivatives x10000", l, r)
        unique_in_interval(f, lo, hi)
        if b == 1:
            irreducible(f, 7)
            print("selected degree", len(f)-1)
            continue
        # Determine the quadratic by solving in Y=(t-4)^2 using the
        # rational root theorem. Only after this step select the real factor.
        def divisors(v):
            v = abs(v)
            return {u for i in range(1, isqrt(v)+1) if v % i == 0
                    for u in (i, v//i)}
        roots = {Fr(s*m, n) for s in (-1, 1) for m in divisors(h[0])
                 for n in divisors(h[-1]) if evaluate(h, Fr(s*m, n)) == 0}
        require(len(roots) == 1, ("centered roots", roots))
        Y = roots.pop()
        m, n = Y.numerator, Y.denominator
        quad = [16*n-m, -8*n, n]
        six = exact_quotient(f, quad)
        require(m > 0 and isqrt(m*n)**2 != m*n, "quadratic splits")
        print("Y =", Y, "quadratic", quad, "signed sextic", six)
        if b == 3:
            # At t=4-sqrt(Y), t(8-t)=b^2, both distances are positive.
            # The square of sqrt((8-t)/8)-sqrt(t/8) is 1-b/4.
            require((4-hi)**2 < Y < (4-lo)**2 and 16-Y == b*b and
                    1-Fr(b, 4) == Fr(1, 4), "radical sign or value")
            irreducible(six, 7)  # optional: certify the unselected cofactor too
            print("selected degree", len(quad)-1)
        else:
            require(hi < 4 and evaluate(quad, lo) < 0, "wrong real factor")
            irreducible(six, 17)
            print("selected degree", len(six)-1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    full = parser.parse_args().full
    mat = make_matrix()
    raw, forms = quartics(mat, full)
    if full:
        lift(forms)
    parity_certificate(mat, raw, full)
    descent()
    examples()
    print("PASS: all independent arithmetic checks completed.")


if __name__ == "__main__":
    main()
