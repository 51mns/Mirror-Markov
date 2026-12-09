# Research note: the two red-branch rows in §6.1

Use the initial triple (1, 1+q, 1+2q+2q²). Following definitions 4.1–4.2 of
[arXiv:2602.14802v1](https://arxiv.org/html/2602.14802v1#S4.SS1), take a positive
left mutation, a negative right mutation, then two negative left mutations.
The last two steps leave the entry m = 1+2q+2q² fixed. At q=1 the first two
red-branch triples have labels (5,13,194) and (5,194,2897).

For the sign **as printed** in [§6.1](https://arxiv.org/html/2602.14802v1#S6),
substitution at q=2 and clearing denominators gives:

| Classical triple | Required equation |
| --- | --- |
| (5,13,194) | 693,588 a₅(2) = 175,515,648 |
| (5,194,2897) | 1,878,175,992 a₅(2) = 475,551,670,272 |

The two cross-products are unequal. Thus no single value, even a rational
one, works on both rows. The example uses genuine triples, independently
of the printed initial indexing convention. With the negative sign of the
actual mutation, these two rows instead fit a₅(q) = q(2+3q).
This observation does not establish that repair on every branch.

Lean checks the coefficient lists and all four mutation identities
(`mutation_path`), the two substituted equations (`printed_rows`),
the contradiction (`printed_sign_counterexample`, `no_common_ratio`),
and the repaired two polynomial identities
(`corrected_two_polynomial_identities`).
