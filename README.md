# Mirror Markov §6.1: a Lean-checked counterexample to the printed formula

An explicit counterexample to the red-branch formula as printed in
[Bittmann et al., arXiv:2602.14802v1, §6.1](https://arxiv.org/html/2602.14802v1#S6).
Research and direction: **なしみるく**. AI-assisted reconstruction and formalization.
Not peer reviewed. This release does not claim to disprove the authors' intended
corrected statement.

## What is checked

- **Main result.** Four exact polynomial mutations in the finite path
  L⁺, R⁻, L⁻, L⁻ are checked coefficientwise. The genuine red-branch triples
  with classical labels (5,13,194) and (5,194,2897) yield incompatible equations
  for a single value of a₅(2) using the printed sign.
  See [the research note](RESEARCH-NOTE.md) and
  [the Lean certificate](Counterexample61.lean).
- **Sign repair on these rows.** With the actual negative mutation sign, both
  rows agree coefficientwise with q(2+3q). This is not an all-branch proof.
- **Supporting work.** [SquaredHalfPlane.lean](SquaredHalfPlane.lean) checks
  the squared recurrence's zero-free right half-plane for every finite path
  and a conditional transfer to nonzero roots of a mirror lift.
  [Supporting.lean](Supporting.lean) checks the norm exchange identity and
  injectivity of a Farey-label fingerprint under the proposed formula.
  These are **not** full Lean formalizations of §§6.2–6.3. The original paper's
  Theorem 4.4 is not re-proved here, and no result about classical Markov
  uniqueness is claimed.

## Reproduce

Use Lean 4.19.0. The main certificate only uses Lean core.
The two supporting files use the mathlib revision pinned in `lakefile.toml`.

```sh
lean --trust=0 Counterexample61.lean
lake update
lake exe cache get
lake env lean --trust=0 SquaredHalfPlane.lean
lake env lean --trust=0 Supporting.lean
```

[Verification log](verification.txt) · [File checksums](SHA256SUMS) ·
[日本語](README.ja.md). The recorded verification used an already built pinned
mathlib checkout. This release reconstructs the checks independently; it
does not reproduce the unrecovered original source files byte for byte.
