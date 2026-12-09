# Proof guide

**Source and conventions.** [Bittmann et al., v1](https://arxiv.org/html/2602.14802v1),
Definitions 4.1–4.2, Theorem 4.4 and §6. Paths store the newest mutation first.
The normalized mirror tree starts at (1,1,1), then (1,1,1+q), then
(1,1+q,1+2q+2q²). BranchStart for the corrected claim requires genuine
consecutive triples with the fixed entry retained; it is not based on inserting
a repeated fixed entry under the printed indexing convention.

## Shared bridge

For a mirror polynomial f, its norm is f(q) f(q⁻¹). The exact, denominator-cleared
mutation gives the product relation for the old and new norms. Using the squared
Markov equation and cancellation in the Laurent ring, that relation gives
the polynomial Vieta recurrence in x=q+q⁻¹. The common modules derive this
correspondence inductively from the exact mirror steps, including the base case.
The extreme coefficients remain strictly positive, and the new center has
strictly greater degree. This also excludes zero as a mirror root.

## §6.1, original and sign-corrected

The printed red sign produces incompatible equations from two genuine rows on
the branch fixing 5. The Lean certificate checks both mutation membership and
the numerical contradiction. For the repaired sign, the numerator obeys an
exchange identity, so the normalized value is unchanged along any fixed branch.
Pairwise Bézout relations and reduction modulo 1+q+q² give divisibility
in the Laurent ring. After a sufficient shift, the quotient lies in ordinary
integer polynomials, because the polynomial divisor has a nonzero constant
term. The corrected invariant norm has no zeros in the closed right half-plane
after transfer to the x-variable. The factorization argument for §6.2 gives
nonnegative coefficients of the corrected invariant, allowing a monomial factor
at zero. Evaluating at 1 recovers the fixed Markov value.

## §6.2

An affine shift of the squared recurrence gives a strict norm-growth
inequality in the closed right half-plane of x. Explicit squared-modulus
inequalities supply the base; the triangle inequality propagates the bound
along either branch. Since Re(q+q⁻¹) has the same sign as Re(q) for q≠0,
all roots of the mirror polynomial are in the open left half-plane.
Factoring a real polynomial into linear and conjugate-pair quadratic factors,
and using the positive value at 1, proves strict positivity of every
coefficient through its degree.

## §6.3

Associate each squared center with its Stern–Brocot label a/b. The top term in
the Vieta mutation gives degree a+b−1 and leading coefficient 2^(b−a)3^(a−1),
with a separate calculation on the constant endpoint. Prime factorization
recovers the label from the coefficient; the label recovers the path.
The exact Laurent norm correspondence and the nonzero constant coefficient
transfer maximum-degree identification from the mirror polynomials to the
squared ones. The initial vertices have distinct maximum degrees and are
handled explicitly.

The checked endpoints and their standard axiom dependencies are listed in
`MirrorMarkovFull.lean` and `VERIFICATION.txt`. This does not re-prove the
separate polynomial-existence theorem (4.4) of the source.
