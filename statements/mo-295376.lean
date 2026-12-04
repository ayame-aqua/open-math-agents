import Mathlib

/-!
# Dirichlet series associated with polynomials

Source: https://mathoverflow.net/questions/295376
Credit: @ayame-aqua

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_295376

/-- The monic polynomial `P_i(x) = ∏_{j=1}^k (x + δ_j^i)` determined by its negated roots `δ`. -/
noncomputable def polyOfRoots (k : ℕ) (δ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ j : Fin k, (Polynomial.X + Polynomial.C (δ j))

/-- The associated Dirichlet series `Z(s) = ∑_{n=1}^∞ 1 / P_n(n)^s`. -/
noncomputable def polyZeta (k : ℕ) (δ : ℕ → Fin k → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (1 : ℂ) / ((polyOfRoots k (δ (n + 1))).eval ((n + 1 : ℕ) : ℂ)) ^ s

/-- The set of allowed poles: `j / k` for integers `j ≤ 1`, excluding non-positive integers. -/
def allowedPoles (k : ℕ) : Set ℂ :=
  {s : ℂ | (∃ j : ℤ, j ≤ 1 ∧ s = (j : ℂ) / (k : ℂ)) ∧ ¬ (∃ m : ℤ, m ≤ 0 ∧ s = (m : ℂ))}

theorem main :
    ∀ (k : ℕ), 0 < k →
    ∀ (δ : ℕ → Fin k → ℂ),
      (∀ i : ℕ, 1 ≤ i → ∃ Q : Polynomial ℝ, Q.map (algebraMap ℝ ℂ) = polyOfRoots k (δ i)) →
      (∀ i : ℕ, 1 ≤ i → ∀ j : Fin k, (-1 : ℝ) < (δ i j).re) →
      (∃ M : ℝ, 0 < M ∧ ∀ i : ℕ, 1 ≤ i → ∀ j : Fin k, ‖δ i j‖ < M) →
      DifferentiableOn ℂ (polyZeta k δ) {s : ℂ | (1 : ℝ) / (k : ℝ) < s.re} ∧
      ∃ F : ℂ → ℂ,
        Meromorphic F ∧
        (∀ s : ℂ, (1 : ℝ) / (k : ℝ) < s.re → F s = polyZeta k δ s) ∧
        (∀ s : ℂ, s ∉ allowedPoles k → AnalyticAt ℂ F s) := by
  sorry

end OMA.S_mo_295376
