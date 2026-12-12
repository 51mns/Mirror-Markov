"""Reproduce the genuine red branch and both normalizations over Z[q]."""
from fractions import Fraction

def add(*rows):
    result = [0] * max(map(len, rows))
    for row in rows:
        for j, coefficient in enumerate(row):
            result[j] += coefficient
    return result

def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out

def exact(f, g):
    a = f.copy()
    out = [0] * (len(f) - len(g) + 1)
    for j in reversed(range(len(out))):
        c, rem = divmod(a[j+len(g)-1], g[-1])
        if rem:
            raise ValueError("nonintegral quotient")
        out[j] = c
        for i, b in enumerate(g):
            a[i+j] -= b*c
    if any(a):
        raise ValueError("nonzero remainder")
    return out

def scale_norm(f, exponent):
    shift = exponent - (len(f) - 1)
    assert shift >= 0
    return [0]*shift + mul(f, f[::-1])

def mutate(m, b, w, sign):
    d = len(w)-1
    return exact(add(scale_norm(m, d+sign), scale_norm(w,d)), b[::-1])

def at(f, x):
    return sum(c*x**j for j,c in enumerate(f))

def row(m, a, b, c, sign):
    d = len(c)-1+sign
    lhs = mul([1,1,1], mul(a,b))
    rhs = add(scale_norm(m,d),scale_norm(b,d+sign),scale_norm(a,d-sign))
    return lhs, rhs

def check():
    m = [1,2,2]
    r = [mutate([1], [1,1], m, 1)]
    r.append(mutate(m, [1], r[0], -1))
    for _ in range(2):
        r.append(mutate(m, r[-2], r[-1], -1))
    assert list(map(sum, r)) == [13,194,2897,43261]
    pairs = []
    for i in range(2):
        triple = r[i:i+3]
        pairs.append(tuple(at(f,2) for f in row(m,*triple,1)))
        a,b = row(m,*triple,-1)
        z = exact(b,a)
        print("Row", i+1, "printed (L,R):", pairs[-1], "corrected Z:", z)
        assert z == [0,2,3]
    assert pairs == [(693588,175515648),(1878175992,475551670272)]
    assert len({Fraction(b,a) for a,b in pairs}) == 2
    print("All red-branch checks passed.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    check()
