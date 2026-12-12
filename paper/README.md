# Stability and uniqueness for mirror Markov polynomials

[Read the preprint](mirror.pdf) · [Edit the LaTeX source](mirror.tex) · [Project sources](https://github.com/51mns/Mirror-Markov/tree/02a2ebd03f13b8d5e8473cfdd7da96251bd90a5f)

AIMath Project, 12 December 2026. Research direction by なしみるく. AI-assisted work, without external peer review.

The note treats [Bittmann et al., version 1](https://arxiv.org/abs/2602.14802v1). It takes the existence of polynomial realizations from Theorem 4.4, proves stability and coefficient positivity, and identifies a vertex from the maximum-degree polynomial. It gives a counterexample to the printed sign of Conjecture 6.1 and a corrected identity on genuine consecutive triples. These results concern the specified mirror tree and make no assertion of classical Markov uniqueness.

Run the following in this directory with Python 3.10 or later and a complete TeX Live installation.

```sh
python3 -B check_mirror.py
pdflatex -halt-on-error mirror.tex
pdflatex -halt-on-error mirror.tex
```

The script uses exact integer polynomial division to generate both red-branch rows. The printed-sign values disagree at 2. With the mutation sign both polynomial quotients equal 2q + 3q². The pinned project contains the unrestricted Lean proofs and replay instructions.
