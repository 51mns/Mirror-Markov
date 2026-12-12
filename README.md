# Mirror Markov

**Lean 4 reconstruction of §§6.1–6.3**

Lean verified · Formal proof release · [Release v0.2.0](https://github.com/51mns/Mirror-Markov/releases/tag/v0.2.0) · [日本語](README.ja.md)

## English preprint

[Read the PDF](paper/mirror.pdf) · [LaTeX](paper/mirror.tex) · [Red-branch check and build instructions](paper/README.md)

The note derives stability and coefficient positivity, recovers a vertex from its center and corrects the fixed-branch sign in version 1. The two counterexample rows can be checked with integer polynomial arithmetic.

## Mathematical statement

Research and direction: なしみるく. AI-assisted reconstruction. Not peer reviewed.
Source: [Bittmann et al., arXiv:2602.14802v1](https://arxiv.org/html/2602.14802v1).

The end-to-end entry point is `MirrorMarkovFull.lean`.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| §6.1 as printed | `MirrorMarkov.printed_sign_counterexample` | Two genuine red-branch rows contradict one another at q=2. |
| Corrected §6.1 | `Mirror61.corrected_61_of_actual_fixed_branch` | On a genuine branch retaining a fixed entry whose value at q=1 is at least 5, the actual mutation sign (blue +, red −) yields one integer polynomial, nonnegative coefficients, the correct value at 1, and the same normalization at every index. The printed auxiliary indexing convention is not used. |
| §6.2 | `MirrorMarkov.Conjecture62.original_conjecture_6_2` | Strict positivity for every coefficient from 0 through the degree of each entry, including both initial vertices and all finite correctly mutated paths. |
| §6.3 | `MirrorMarkov.Conjecture63.original_conjecture_6_3` | Two triples in the fixed tree sharing a maximum-degree polynomial are equal; includes both initial vertices. |

The exact relation `Mutation.Realizes` records the integer-polynomial
mutation equations from Definitions 4.1–4.2. Degree and norm
correspondence are derived within Lean, not postulated as axioms.
Existence of an integer-polynomial lift at every path (paper Theorem 4.4)
is a separate source theorem and is not re-proved. For §6.1, the
certificate assumes an actual sequence of exact polynomial mutations on
the specified fixed branch, and establishes the conclusion for every
index without any finite enumeration cutoff.

This is a December 2026 reconstruction, not the original November source.
No claim is made about classical Markov uniqueness.

## Reproduce

Lean 4.19.0, mathlib pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
With elan and Lake available, in the source directory run:

```sh
lake update
lake exe cache get
lake env sh ./replay.sh
```

The script compiles all local modules into a temporary directory and runs the
end-to-end entry point at trust level zero. The dependency cache is not a
cache of any local proof files. `VERIFICATION.txt` records the saved run.

## Citation and research portfolio

[Citation metadata](CITATION.cff) · [AIMath Research](https://github.com/51mns/AIMath-Research) · [Local TP2](https://github.com/51mns/Local-TP2)
