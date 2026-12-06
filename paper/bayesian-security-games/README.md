# Exponential Path-Following and Central-Path Lower Bounds for Bayesian Simple Security Games

Companion repository for the paper:

> **Exponential Path-Following and Central-Path Lower Bounds for Bayesian Simple Security Games**
> Lewis Tang (Independent Researcher), December 2026

## Overview

This repository provides the full LaTeX manuscript, compiled PDF, machine-checked Lean 4 formalization, and exact rational / numerical verification scripts addressing Conitzer's open problem on computing Bayes–Nash equilibria in Bayesian simple security games (`arXiv:2610.08796`).

### Contents
- `main.tex` / `bayesian_security_games.pdf`: Complete 15-page manuscript (Theorems 1–6, TikZ figures, Tables 1–4, Lean 4 verification map).
- `BayesianSecurityGames.lean`: Standalone Lean 4 (`v4.33.1`, Mathlib) formalization verifying 10 core theorems and lemmas with zero `sorry`, zero warnings, and standard axioms only (`[propext, Classical.choice, Quot.sound]`):
  - `lambda_monotonicity` & `lambda_budget_antitone` (Theorem 2.2 / Corollary 2.3)
  - `cycle_potential_strict_decrease` (Theorem 3.1)
  - `expGame_exact_BNE`, `expGame_strictly_increasing_budget`, `expGame_base_type_flips`, `expGame_single_perturbed_slope` (Theorem 4.2, for all `d : ℕ`)
  - `mMatrix_L1_accretive`, `mMatrix_injective`, `gain2Chain_pStar_witness` (Theorem 6.1)
  - `logBarrier_convex_subgradient` (Lemma 7.3)
- `scripts/verify_exact_rational_Gd.py`: Exact `fractions.Fraction` verifier for $G_d$ ($d = 1 \dots 8$, all $2^d + 1$ rational equilibria at $\lambda = 1$).
- `scripts/verify_exp_security_game.py`: Exact two-phase $\lambda$-homotopy pivot counts on $G_d$ ($d = 1 \dots 8$).
- `scripts/test_true_norm_ipm.py`: Adaptive M-matrix log-barrier IPM vs. $\lambda$-homotopy head-to-head on $G_d$ ($d = 1 \dots 9$).
- `scripts/certify_Hd_theorem6.py`: Direct numerical certification of all $2^d + 1$ alternating central-path points on the coupled integer-budget family $H_d^{\mathrm{bud}}$.

## Verification

### Lean 4
```bash
lake exe cache get
lake build BayesianSecurityGames
```
Or directly inside an existing Lean `v4.33.1` + Mathlib workspace:
```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false BayesianSecurityGames.lean
```

### Python Exact Rational & Central-Path Checks
```bash
python scripts/verify_exact_rational_Gd.py
python scripts/certify_Hd_theorem6.py
```

## License
Apache-2.0
