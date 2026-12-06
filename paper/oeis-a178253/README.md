# Odious Powers of Evil Numbers (OEIS A178253) — Paper & Lean 4 Artifact

This directory contains the *Journal of Integer Sequences (JIS)* LaTeX manuscript and standalone Lean 4 verification files for:

> **Odious Powers of Evil Numbers: Lacunary Asymptotics and Mechanized Classification of Weight-4 Bases**  
> Lewis Tang (`ayameaqua.lewis.tang@gmail.com`)

## Contents

- `main.tex`: Complete LaTeX manuscript formatted for the *Journal of Integer Sequences (JIS)* (`\seqnum{A178253}`, AMS 2020 classification, 4 verified tables, proofs, and bibliography).
- `LacunaryOdious.lean`: Self-contained Lean 4 (`v4.33.1` + `Mathlib`) formalization of:
  - `digits_two_sum_separated` (Lemma 2: separated block-sum binary popcount additivity)
  - `lacunary_weight_two_mod_four_square_exact` & `_odious` (Theorem 6: all $k \equiv 2 \pmod 4$)
  - `G4_even_of_not_dvd`, `G4_mod_two_four_mul`, `G4_even_lt_24`, `G4_odd_24` (exact $S_4$-involution parity & minimality of $m = 24$)
  - `weight_four_pow_eq_G4` & `lacunary_weight_four_exact_24` (Theorem 7: exact $a(y) = 24$ for lacunary weight-4 integers)
- `../reductions/oeis-a178253.R1.H1.R1.lean`: Complete Lean 4 formalization of Theorem 8 (unconditional proof for 100% of odd weight-4 bases with $y \equiv 3 \pmod 4$, $y \ne 15$, and $y \equiv 5 \pmod 8$, via the 6 unimodular chambers, 70 rays, and verified polynomial reflection engine).

## Compiling the Paper to PDF

Upload `main.tex` to [Overleaf](https://www.overleaf.com) (using `pdfLaTeX`), or compile locally with TeX Live / MiKTeX:

```bash
pdflatex main.tex
pdflatex main.tex
```

## Submission Checklist (JIS)

1. Compile `main.tex` to PDF and visually inspect page breaks and table alignment.
2. Create a clean standalone GitHub repository (e.g., `ayame-aqua/oeis-a178253-lean`) containing `LacunaryOdious.lean` and the standalone weight-4 Lean 4 module, update the URL in Section 5 of `main.tex`, and test `lake build` from scratch.
3. Submit **exclusively to one journal at a time** (recommended order: **Journal of Integer Sequences (JIS)** → fallback **INTEGERS** → fallback **NNTDM**). Posting a preprint on **arXiv** (`math.NT`) before or during review is allowed and encouraged; simultaneous submission to multiple journals is strictly prohibited.
