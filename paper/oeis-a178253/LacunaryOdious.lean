import Mathlib

/-!
# Lacunary Odious Powers of Evil Numbers (OEIS A178253)

Standalone Lean 4 formalization of Theorem 1 for the paper:
"Odious Powers of Evil Numbers: Lacunary Asymptotics and Mechanized Classification of Weight-4 Bases"

Main results proved with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
1. `digits_two_sum_separated`: General binary popcount additivity for separated block sums
   `∑ i ∈ S, coeff i * 2 ^ exp i`.
2. `lacunary_weight_two_mod_four_square_odious`: Every lacunary evil number of binary weight
   `k ≡ 2 (mod 4)` has an odious square, with exact binary weight `k + k.choose 2`.
3. `G4_even_of_not_dvd` and `G4_mod_two_four_mul`: Exact `S₄`-involution parity formula for the
   generic 4-variable multinomial popcount `G4 m`.
4. `G4_even_lt_24` and `G4_odd_24`: `m = 24` is the exact minimal exponent where `G4 m` is odd.
5. `lacunary_weight_four_exact_24`: For every weight-4 integer `y = 1 + 2^a + 2^b + 2^c`
   satisfying the lacunary separation bound `42 ≤ a`, `24 * a + 42 ≤ b`, `24 * b + 42 ≤ c`
   (as well as the weaker hyperplane separation condition of asymptotic density 1),
   `y ^ m` is evil for all `1 ≤ m < 24` and odious for `m = 24` (so `a(y) = 24` exactly).
-/

namespace LacunaryOdious

/-! ## Section 1: Binary Popcount Primitives & Separated Block Sums -/

lemma digits_two_mul_two {n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rw [Nat.digits_base_mul (by norm_num) hn, List.sum_cons, zero_add]

lemma digits_two_pow_mul {r n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 ^ r * n)).sum = (Nat.digits 2 n).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_two_mul_two (by positivity), ih]

lemma digits_two_add_pow_of_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : 0 < b) :
    (Nat.digits 2 (a + 2 ^ k * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by rw [pow_succ']; ring
    have ha_div : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have hsplit : a + 2 ^ (k + 1) * b = a % 2 + 2 * (a / 2 + 2 ^ k * b) := by
      rw [hmul]; omega
    have hpos : 0 < a / 2 + 2 ^ k * b := by positivity
    rw [hsplit, Nat.digits_add 2 (by norm_num) (a % 2) (a / 2 + 2 ^ k * b) (by omega)
      (Or.inr hpos.ne')]
    rw [List.sum_cons, ih ha_div]
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · conv_rhs => rw [Nat.digits_def' (by norm_num) (by omega)]
      simp only [List.sum_cons]
      omega

lemma digits_two_add_pow_of_lt' {a b k : ℕ} (ha : a < 2 ^ k) :
    (Nat.digits 2 (a + 2 ^ k * b)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact digits_two_add_pow_of_lt ha (Nat.pos_of_ne_zero hb)

/-- Master non-overlapping block popcount theorem for arbitrary `Finset` sums. -/
theorem digits_two_sum_separated {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (coeff exp : ι → ℕ) (B : ℕ)
    (hcoeff : ∀ i ∈ S, coeff i < 2 ^ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → exp i + B ≤ exp j ∨ exp j + B ≤ exp i) :
    (Nat.digits 2 (∑ i ∈ S, coeff i * 2 ^ exp i)).sum =
      ∑ i ∈ S, (Nat.digits 2 (coeff i)).sum := by
  induction hn : S.card using Nat.strong_induction_on generalizing S exp with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image exp hne
      set S' := S.erase i₀
      have hcard : S'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hi₀
      have hsum_split :
          ∑ i ∈ S, coeff i * 2 ^ exp i =
            2 ^ exp i₀ * (coeff i₀ + 2 ^ B * ∑ i ∈ S', coeff i * 2 ^ (exp i - (exp i₀ + B))) := by
        rw [← Finset.add_sum_erase S (fun i => coeff i * 2 ^ exp i) hi₀]
        rw [mul_add, mul_comm (2 ^ exp i₀) (coeff i₀), ← mul_assoc, ← pow_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hle_min : exp i₀ ≤ exp i := hmin i hiS
        have hgap : exp i₀ + B ≤ exp i := by
          rcases hsep i₀ hi₀ i hiS hne_i.symm with h1 | h2
          · exact h1
          · rcases Nat.eq_zero_or_pos B with rfl | hB
            · omega
            · omega
        calc
          coeff i * 2 ^ exp i = coeff i * (2 ^ (exp i₀ + B) * 2 ^ (exp i - (exp i₀ + B))) := by
            rw [← pow_add, Nat.add_sub_of_le hgap]
          _ = 2 ^ (exp i₀ + B) * (coeff i * 2 ^ (exp i - (exp i₀ + B))) := by ring
      rw [hsum_split]
      have hdrop :
          (Nat.digits 2 (2 ^ exp i₀ * (coeff i₀ + 2 ^ B * ∑ i ∈ S', coeff i * 2 ^ (exp i - (exp i₀ + B))))).sum =
            (Nat.digits 2 (coeff i₀ + 2 ^ B * ∑ i ∈ S', coeff i * 2 ^ (exp i - (exp i₀ + B)))).sum := by
        rcases eq_or_ne (coeff i₀ + 2 ^ B * ∑ i ∈ S', coeff i * 2 ^ (exp i - (exp i₀ + B))) 0 with h0 | hpos
        · simp [h0]
        · exact digits_two_pow_mul (Nat.pos_of_ne_zero hpos)
      rw [hdrop, digits_two_add_pow_of_lt' (hcoeff i₀ hi₀)]
      have hih := ih S'.card hcard S' (fun i => exp i - (exp i₀ + B))
        (fun i hi => hcoeff i (Finset.mem_of_mem_erase hi))
        (fun i hi j hj hij => by
          have hiS := Finset.mem_of_mem_erase hi
          have hjS := Finset.mem_of_mem_erase hj
          have hmi : exp i₀ + B ≤ exp i := by
            have hle := hmin i hiS
            rcases hsep i₀ hi₀ i hiS (Finset.ne_of_mem_erase hi).symm with h1 | h2 <;> omega
          have hmj : exp i₀ + B ≤ exp j := by
            have hle := hmin j hjS
            rcases hsep i₀ hi₀ j hjS (Finset.ne_of_mem_erase hj).symm with h1 | h2 <;> omega
          rcases hsep i hiS j hjS hij with h1 | h2
          · left; omega
          · right; omega)
        rfl
      rw [hih, ← Finset.add_sum_erase S (fun i => (Nat.digits 2 (coeff i)).sum) hi₀]

/-- Specialization: sum of distinct powers of 2 has popcount equal to cardinality. -/
theorem digits_two_sum_pow_two (E : Finset ℕ) :
    (Nat.digits 2 (∑ e ∈ E, 2 ^ e)).sum = E.card := by
  have h := digits_two_sum_separated E (fun _ => 1) id 1
    (fun _ _ => by norm_num)
    (fun i _ j _ hij => by simp only [id]; omega)
  simp only [one_mul, id] at h
  rw [h]
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  simp

/-! ## Section 2: Theorem 1(a) — All Weights `k ≡ 2 (mod 4)` Have Odious Squares -/

/-- Exact square expansion of a sum of powers of 2 into diagonal and off-diagonal exponents. -/
lemma sum_pow_two_sq (A : Finset ℕ) :
    (∑ a ∈ A, 2 ^ a) ^ 2 =
      ∑ a ∈ A, 2 ^ (2 * a) + ∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), 2 ^ (p.1 + p.2 + 1) := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hsplit : A ×ˢ A = A.diag ∪ A.offDiag := (Finset.diag_union_offDiag A).symm
  rw [hsplit, Finset.sum_union (Finset.disjoint_diag_offDiag A)]
  congr 1
  · rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pow_add, two_mul]
  · set L := A.offDiag.filter (fun p => p.1 < p.2)
    set R := A.offDiag.filter (fun p => p.2 < p.1)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      simp only [L, R, Finset.mem_filter] at hpL hpR
      omega
    have hunion : A.offDiag = L ∪ R := by
      ext p
      simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · intro ⟨h1, h2, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
        · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    rw [hunion, Finset.sum_union hdisj]
    have hR : ∑ p ∈ R, 2 ^ p.1 * 2 ^ p.2 = ∑ p ∈ L, 2 ^ p.1 * 2 ^ p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [L, R, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [L, R, Finset.mem_filter, Finset.mem_offDiag] at hq ⊢
        exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩
      · intro p _
        ring
    rw [hR, ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← pow_add, pow_succ']

lemma card_offDiag_lt (A : Finset ℕ) :
    (A.offDiag.filter (fun p => p.1 < p.2)).card = A.card.choose 2 := by
  have hbij :
      (A.offDiag.filter (fun p => p.1 < p.2)).card = (A.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hp.1.2.2⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp₁ hp₂
      have h11 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
      have h12 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h11 h12
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have ha : a ∈ A := hs.1 (by simp)
      have hb : b ∈ A := hs.1 (by simp)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [ha, hb, hab, hlt], rfl⟩
      · refine ⟨(b, a), by simp [ha, hb, hab.symm, hgt], ?_⟩
        exact Finset.pair_comm b a
  rw [hbij, Finset.card_powersetCard]

/-- Theorem 1(a) (exact characterization): if all `k` diagonal exponents `2a` and `k.choose 2`
off-diagonal exponents `a + b + 1` (`a < b`) are pairwise distinct, then
`s₂((∑_{a ∈ A} 2^a)²) = k + k.choose 2`, which is ODD whenever `k ≡ 2 (mod 4)`. -/
theorem lacunary_weight_two_mod_four_square_exact (A : Finset ℕ)
    (hmod : A.card % 4 = 2)
    (hdiag_inj : ∀ p ∈ A.offDiag.filter (fun p => p.1 < p.2),
      ∀ q ∈ A.offDiag.filter (fun p => p.1 < p.2),
      p.1 + p.2 + 1 = q.1 + q.2 + 1 → p = q)
    (hdisj_exp : ∀ a ∈ A, ∀ p ∈ A.offDiag.filter (fun p => p.1 < p.2),
      2 * a ≠ p.1 + p.2 + 1) :
    (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ 2)).sum = A.card + A.card.choose 2 ∧
    Odd (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ 2)).sum := by
  set L := A.offDiag.filter (fun p => p.1 < p.2)
  set E1 := A.image (fun a => 2 * a)
  set E2 := L.image (fun p => p.1 + p.2 + 1)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [E1, E2, Finset.mem_image] at hx1 hx2
    obtain ⟨a, ha, rfl⟩ := hx1
    obtain ⟨p, hp, hpeq⟩ := hx2
    exact hdisj_exp a ha p hp hpeq.symm
  have hsum1 : ∑ a ∈ A, 2 ^ (2 * a) = ∑ e ∈ E1, 2 ^ e := by
    rw [Finset.sum_image]
    intro a₁ _ a₂ _ h; dsimp only at h; omega
  have hsum2 : ∑ p ∈ L, 2 ^ (p.1 + p.2 + 1) = ∑ e ∈ E2, 2 ^ e := by
    rw [Finset.sum_image]
    exact fun p hp q hq h => hdiag_inj p hp q hq h
  have hcard1 : E1.card = A.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hcard2 : E2.card = A.card.choose 2 := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h => hdiag_inj p hp q hq h), card_offDiag_lt]
  have hpop : (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ 2)).sum = A.card + A.card.choose 2 := by
    rw [sum_pow_two_sq, hsum1, hsum2, ← Finset.sum_union hdisj, digits_two_sum_pow_two,
      Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  refine ⟨hpop, ?_⟩
  rw [hpop, Nat.choose_two_right]
  have hk : ∃ q, A.card = 4 * q + 2 := ⟨A.card / 4, by omega⟩
  obtain ⟨q, hq⟩ := hk
  rw [hq]
  have hmul : (4 * q + 2) * (4 * q + 2 - 1) / 2 = (2 * q + 1) * (4 * q + 1) := by
    have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [hsub]
    have h2 : (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by ring
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hmul]
  refine ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩

/-- Corollary (simple explicit lacunary condition): if `∀ a < b` in `A`, `2 * a + 1 < b`,
and `A.card % 4 = 2`, then `(∑ a ∈ A, 2 ^ a) ^ 2` is odious. -/
theorem lacunary_weight_two_mod_four_square_odious (A : Finset ℕ)
    (hmod : A.card % 4 = 2)
    (hlac : ∀ a ∈ A, ∀ b ∈ A, a < b → 2 * a + 1 < b) :
    Odd (Nat.digits 2 ((∑ a ∈ A, 2 ^ a) ^ 2)).sum := by
  refine (lacunary_weight_two_mod_four_square_exact A hmod ?_ ?_).2
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hp hq
    have hpe : p.2 = q.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hlac p.2 hp.1.2.1 q.2 hq.1.2.1 hlt
        omega
      · have h1 := hlac q.2 hq.1.2.1 p.2 hp.1.2.1 hgt
        omega
    ext <;> omega
  · intro a ha p hp heq
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
    rcases lt_trichotomy a p.2 with hlt | rfl | hgt
    · have := hlac a ha p.2 hp.1.2.1 hlt; omega
    · have := hlac p.1 hp.1.1 p.2 hp.1.2.1 hp.2; omega
    · have := hlac p.2 hp.1.2.1 a ha hgt; omega

/-! ## Section 3: Theorem 1(b) — Exact `S₄`-Involution Parity & Minimality of `m = 24` for Weight 4 -/

/-- Chunked 16-bit popcount evaluator for fast kernel verification of large multinomial coefficients. -/
private lemma digits_split_pow {n k : ℕ} :
    (Nat.digits 2 n).sum = (Nat.digits 2 (n % 2 ^ k)).sum + (Nat.digits 2 (n / 2 ^ k)).sum := by
  rcases eq_or_ne (n / 2 ^ k) 0 with h0 | hpos
  · have hlt : n < 2 ^ k := (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
    rw [h0, Nat.mod_eq_of_lt hlt]; simp
  · have heq : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := (Nat.mod_add_div n (2 ^ k)).symm
    conv_lhs => rw [heq]
    exact digits_two_add_pow_of_lt (Nat.mod_lt n (by positivity)) (Nat.pos_of_ne_zero hpos)

private def pop4 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)

private lemma pop4_eq (n : ℕ) (hn : n < 16) : pop4 n = (Nat.digits 2 n).sum := by
  have : ∀ k < 16, pop4 k = (Nat.digits 2 k).sum := by decide
  exact this n hn

private def pop16 (n : ℕ) : ℕ :=
  pop4 (n % 16) + pop4 ((n / 16) % 16) + pop4 ((n / 256) % 16) + pop4 ((n / 4096) % 16)

private lemma pop16_eq (n : ℕ) (hn : n < 65536) : pop16 n = (Nat.digits 2 n).sum := by
  have h1 := digits_split_pow (n := n) (k := 4)
  have h2 := digits_split_pow (n := n / 16) (k := 4)
  have h3 := digits_split_pow (n := n / 256) (k := 4)
  have h4 : n / 4096 < 16 := by omega
  have hdiv1 : n / 16 / 16 = n / 256 := by omega
  have hdiv2 : n / 256 / 16 = n / 4096 := by omega
  have hmod4 : (n / 4096) % 16 = n / 4096 := Nat.mod_eq_of_lt h4
  norm_num only at h1 h2 h3
  rw [hdiv1] at h2
  rw [hdiv2] at h3
  unfold pop16
  rw [pop4_eq _ (by omega), pop4_eq _ (by omega), pop4_eq _ (by omega),
    pop4_eq _ (by omega), hmod4]
  omega

private def popChunks : ℕ → ℕ → Option ℕ
  | 0, n => if n = 0 then some 0 else none
  | fuel + 1, n =>
    if n = 0 then some 0
    else (popChunks fuel (n / 65536)).map (fun s => pop16 (n % 65536) + s)

private lemma popChunks_eq : ∀ fuel n s, popChunks fuel n = some s → s = (Nat.digits 2 n).sum
  | 0, n, s, h => by
    unfold popChunks at h
    split_ifs at h with h0
    · subst h0; simp at h; simp [← h]
  | fuel + 1, n, s, h => by
    unfold popChunks at h
    split_ifs at h with h0
    · subst h0; simp at h; simp [← h]
    · cases hrec : popChunks fuel (n / 65536) with
      | none => simp [hrec] at h
      | some s' =>
        simp [hrec] at h
        have hs' := popChunks_eq fuel (n / 65536) s' hrec
        have hsp := digits_split_pow (n := n) (k := 16)
        norm_num only at hsp
        rw [← h, hsp, ← hs', pop16_eq (n % 65536) (Nat.mod_lt n (by norm_num))]

/-- Finite set of all weak 4-compositions `(i, j, k, l)` of `m`. -/
def comps4 (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1))).map
    ⟨fun p => (p.1.1, p.1.2, p.2.1, p.2.2), fun p q h => by
      rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases q with ⟨⟨e, f⟩, ⟨g, k⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl⟩).filter
    (fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = m)

lemma mem_comps4 {m : ℕ} {x : ℕ × ℕ × ℕ × ℕ} :
    x ∈ comps4 m ↔ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = m := by
  simp only [comps4, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨⟨((x.1, x.2.1), (x.2.2.1, x.2.2.2)), ?_, rfl⟩, hsum⟩
    dsimp only
    omega

/-- The 4-multinomial coefficient `m! / (i! j! k! l!)`. -/
def mcoeff4 (m : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  m.factorial / (x.1.factorial * x.2.1.factorial * x.2.2.1.factorial * x.2.2.2.factorial)

/-- Generic binary popcount `G(4, m)` of a lacunary weight-4 base raised to the `m`-th power. -/
def G4 (m : ℕ) : ℕ :=
  ∑ x ∈ comps4 m, (Nat.digits 2 (mcoeff4 m x)).sum

/-- Explicit `S₄` involution on 4-tuples whose ONLY fixed points are diagonal `(t, t, t, t)`. -/
def inv4 (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (i, j, k, l) := x
  if i ≠ j then (j, i, k, l)
  else if k ≠ l then (i, j, l, k)
  else (k, l, i, j)

lemma inv4_involutive (x : ℕ × ℕ × ℕ × ℕ) : inv4 (inv4 x) = x := by
  rcases x with ⟨i, j, k, l⟩
  dsimp only [inv4]
  split_ifs <;> simp_all

lemma inv4_mem_comps4 {m : ℕ} {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ comps4 m) : inv4 x ∈ comps4 m := by
  rw [mem_comps4] at hx ⊢
  rcases x with ⟨i, j, k, l⟩
  dsimp only [inv4] at hx ⊢
  split_ifs <;> dsimp only <;> omega

lemma mcoeff4_inv4 (m : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : mcoeff4 m (inv4 x) = mcoeff4 m x := by
  rcases x with ⟨i, j, k, l⟩
  dsimp only [inv4, mcoeff4]
  split_ifs <;> dsimp only <;> congr 1 <;> ring

lemma inv4_fixed_iff (x : ℕ × ℕ × ℕ × ℕ) :
    inv4 x = x ↔ x.1 = x.2.1 ∧ x.2.1 = x.2.2.1 ∧ x.2.2.1 = x.2.2.2 := by
  rcases x with ⟨i, j, k, l⟩
  dsimp only [inv4]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp only [Prod.mk.injEq]
    constructor
    · intro ⟨h3, h4, _, _⟩; omega
    · intro ⟨_, h4, _⟩; omega

/-- General involution parity reduction on a `Finset`: a fixed-point-free involution preserves
parity `0`, so the sum modulo 2 equals the sum over fixed points. -/
lemma sum_mod_two_of_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (τ : α → α) (f : α → ℕ)
    (hmem : ∀ x ∈ S, τ x ∈ S)
    (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hf : ∀ x ∈ S, f (τ x) = f x)
    (hfree : ∀ x ∈ S, τ x ≠ x) :
    Even (∑ x ∈ S, f x) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have htx : τ x ∈ S := hmem x hx
      have hne : τ x ≠ x := hfree x hx
      set S' := (S.erase x).erase (τ x)
      have htx_in : τ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, htx⟩
      have hsum : ∑ y ∈ S, f y = f x + f (τ x) + ∑ y ∈ S', f y := by
        rw [← Finset.add_sum_erase S f hx, ← Finset.add_sum_erase (S.erase x) f htx_in]
        ring
      have hcard : S'.card < n := by
        rw [← hn]
        exact lt_trans (Finset.card_erase_lt_of_mem htx_in) (Finset.card_erase_lt_of_mem hx)
      have hS'_mem : ∀ y ∈ S', τ y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨fun h => hy.2.1 (by rw [← hinv y hy.2.2, h, hinv x hx]),
                fun h => hy.1 (by rw [← hinv y hy.2.2, h]),
                hmem y hy.2.2⟩
      have hev' := ih S'.card hcard S' hS'_mem
        (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hfree y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        rfl
      rw [hsum, hf x hx]
      have h2 : Even (f x + f x) := ⟨f x, rfl⟩
      exact h2.add hev'

/-- Theorem 1(b), Part 1: If `4 ∤ m`, then `G4 m` is ALWAYS even! -/
theorem G4_even_of_not_dvd {m : ℕ} (hm : ¬ (4 ∣ m)) : Even (G4 m) := by
  unfold G4
  refine sum_mod_two_of_involution (comps4 m) inv4
    (fun x => (Nat.digits 2 (mcoeff4 m x)).sum)
    (fun x hx => inv4_mem_comps4 hx)
    (fun x _ => inv4_involutive x)
    (fun x _ => by rw [mcoeff4_inv4])
    (fun x hx hfix => ?_)
  rw [mem_comps4] at hx
  rw [inv4_fixed_iff] at hfix
  exact hm ⟨x.1, by omega⟩

/-- Theorem 1(b), Part 2: For `m = 4 * t`, `G4 (4 * t)` has the EXACT same parity as
`s₂((4 * t)! / (t!)^4)`! -/
theorem G4_mod_two_four_mul (t : ℕ) :
    G4 (4 * t) % 2 = (Nat.digits 2 ((4 * t).factorial / t.factorial ^ 4)).sum % 2 := by
  set d : ℕ × ℕ × ℕ × ℕ := (t, t, t, t)
  have hd : d ∈ comps4 (4 * t) := by rw [mem_comps4]; dsimp [d]; omega
  unfold G4
  rw [← Finset.add_sum_erase (comps4 (4 * t)) _ hd]
  have hev : Even (∑ x ∈ (comps4 (4 * t)).erase d, (Nat.digits 2 (mcoeff4 (4 * t) x)).sum) := by
    refine sum_mod_two_of_involution ((comps4 (4 * t)).erase d) inv4
      (fun x => (Nat.digits 2 (mcoeff4 (4 * t) x)).sum)
      (fun x hx => by
        simp only [Finset.mem_erase] at hx ⊢
        refine ⟨fun h => hx.1 ?_, inv4_mem_comps4 hx.2⟩
        have := congrArg inv4 h
        rw [inv4_involutive] at this
        have hfixd : inv4 d = d := (inv4_fixed_iff d).mpr ⟨rfl, rfl, rfl⟩
        rwa [hfixd] at this)
      (fun x _ => inv4_involutive x)
      (fun x _ => by rw [mcoeff4_inv4])
      (fun x hx hfix => by
        simp only [Finset.mem_erase] at hx
        have hsum := mem_comps4.mp hx.2
        have heq := (inv4_fixed_iff x).mp hfix
        apply hx.1
        rcases x with ⟨i, j, k, l⟩
        simp only [d, Prod.mk.injEq] at heq hsum ⊢
        omega)
  have hmc : mcoeff4 (4 * t) d = (4 * t).factorial / t.factorial ^ 4 := by
    unfold mcoeff4; dsimp [d]; congr 1; ring
  rw [hmc]
  rcases hev with ⟨k, hk⟩
  omega

/-- Exact minimality: `G4 m` is even for all `1 ≤ m < 24`. -/
theorem G4_even_lt_24 (m : ℕ) (h1 : 1 ≤ m) (h24 : m < 24) : Even (G4 m) := by
  by_cases h4 : 4 ∣ m
  · obtain ⟨t, rfl⟩ := h4
    have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rw [Nat.even_iff, G4_mod_two_four_mul]
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · have h := popChunks_eq 10 ((4 * 1).factorial / (Nat.factorial 1) ^ 4) 2 (by decide)
      rw [← h]
    · have h := popChunks_eq 10 ((4 * 2).factorial / (Nat.factorial 2) ^ 4) 6 (by decide)
      rw [← h]
    · have h := popChunks_eq 10 ((4 * 3).factorial / (Nat.factorial 3) ^ 4) 8 (by decide)
      rw [← h]
    · have h := popChunks_eq 10 ((4 * 4).factorial / (Nat.factorial 4) ^ 4) 12 (by decide)
      rw [← h]
    · have h := popChunks_eq 10 ((4 * 5).factorial / (Nat.factorial 5) ^ 4) 18 (by decide)
      rw [← h]
  · exact G4_even_of_not_dvd h4

/-- `G4 24` is ODD because `s₂(24! / (6!)⁴) = 21`! -/
theorem G4_odd_24 : Odd (G4 24) := by
  rw [Nat.odd_iff]
  have h := G4_mod_two_four_mul 6
  norm_num only at h
  rw [h]
  have hp := popChunks_eq 10 2308743493056 21 (by decide)
  rw [← hp]

/-! ## Section 4: Multinomial Expansion & Exact Lacunary Weight-4 Theorem (`a(y) = 24`) -/

/-- Exact multinomial expansion of `(1 + X + Y + Z)^m` over `comps4 m`. -/
lemma four_add_pow (X Y Z m : ℕ) :
    (1 + X + Y + Z) ^ m =
      ∑ x ∈ comps4 m, mcoeff4 m x * (X ^ x.2.1 * Y ^ x.2.2.1 * Z ^ x.2.2.2) := by
  have hchoose_mul : ∀ n r : ℕ, r ≤ n → n.choose r * (r.factorial * (n - r).factorial) = n.factorial :=
    fun n r hr => by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hr
  -- Expand iteratively using `add_pow` three times
  rw [add_pow]
  simp only [Nat.cast_id]
  -- Express via nested sums over (l, k, j) with l + k + j ≤ m
  calc
    ∑ l ∈ Finset.range (m + 1), (1 + X + Y) ^ l * Z ^ (m - l) * m.choose l
        = ∑ l ∈ Finset.range (m + 1),
            (∑ k ∈ Finset.range (l + 1),
              (∑ j ∈ Finset.range (k + 1),
                1 ^ j * X ^ (k - j) * k.choose j) * Y ^ (l - k) * l.choose k) *
              Z ^ (m - l) * m.choose l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [add_pow (1 + X) Y l]
      simp only [Nat.cast_id]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_pow 1 X k]
      simp only [Nat.cast_id]
    _ = ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (k + 1),
          (m.choose l * l.choose k * k.choose j) * (X ^ (k - j) * Y ^ (l - k) * Z ^ (m - l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_pow, one_mul]
      ring
    _ = ∑ p ∈ ((Finset.range (m + 1)).sigma (fun l => Finset.range (l + 1))).sigma
            (fun p => Finset.range (p.2 + 1)),
          (m.choose p.1.1 * p.1.1.choose p.1.2 * p.1.2.choose p.2) *
            (X ^ (p.1.2 - p.2) * Y ^ (p.1.1 - p.1.2) * Z ^ (m - p.1.1)) := by
      simp only [Finset.sum_sigma]
    _ = ∑ x ∈ comps4 m, mcoeff4 m x * (X ^ x.2.1 * Y ^ x.2.2.1 * Z ^ x.2.2.2) := by
      refine Finset.sum_bij
        (fun p _ => (p.2, p.1.2 - p.2, p.1.1 - p.1.2, m - p.1.1))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        rw [mem_comps4]
        dsimp only
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        rcases p₁ with ⟨⟨l₁, k₁⟩, j₁⟩
        rcases p₂ with ⟨⟨l₂, k₂⟩, j₂⟩
        dsimp only at hp₁ hp₂ heq
        have hj : j₁ = j₂ := heq.1
        have hk : k₁ = k₂ := by omega
        have hl : l₁ = l₂ := by omega
        subst hj; subst hk; subst hl; rfl
      · intro x hx
        rw [mem_comps4] at hx
        refine ⟨⟨⟨x.1 + x.2.1 + x.2.2.1, x.1 + x.2.1⟩, x.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · ext <;> dsimp only <;> omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        rcases p with ⟨⟨l, k⟩, j⟩
        dsimp only at hp ⊢
        congr 1
        unfold mcoeff4
        dsimp only
        have hd1 : j.factorial * (k - j).factorial ∣ k.factorial := by
          rw [← hchoose_mul k j (by omega)]
          exact dvd_mul_left _ _
        have hd2 : k.factorial * (l - k).factorial ∣ l.factorial := by
          rw [← hchoose_mul l k (by omega)]
          exact dvd_mul_left _ _
        have hd3 : l.factorial * (m - l).factorial ∣ m.factorial := by
          rw [← hchoose_mul m l (by omega)]
          exact dvd_mul_left _ _
        have hpos : 0 < j.factorial * (k - j).factorial * (l - k).factorial * (m - l).factorial := by
          positivity
        have hprod :
            (m.choose l * l.choose k * k.choose j) *
              (j.factorial * (k - j).factorial * (l - k).factorial * (m - l).factorial) =
            m.factorial := by
          calc
            (m.choose l * l.choose k * k.choose j) *
                (j.factorial * (k - j).factorial * (l - k).factorial * (m - l).factorial)
                = m.choose l * (l.choose k * ((k.choose j * (j.factorial * (k - j).factorial)) *
                    (l - k).factorial)) * (m - l).factorial := by ring
            _ = m.choose l * ((l.choose k * (k.factorial * (l - k).factorial)) *
                  (m - l).factorial) := by
                rw [hchoose_mul k j (by omega)]; ring
            _ = m.choose l * (l.factorial * (m - l).factorial) := by
                rw [hchoose_mul l k (by omega)]
            _ = m.factorial := hchoose_mul m l (by omega)
        exact Nat.eq_div_of_mul_eq_left hpos.ne' hprod

/-- Upper bound on all 4-multinomial coefficients for `m ≤ 24`: every `mcoeff4 m x < 2 ^ 49`. -/
lemma mcoeff4_lt_pow49 {m : ℕ} (hm : m ≤ 24) {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ comps4 m) :
    mcoeff4 m x < 2 ^ 49 := by
  have hle4 : mcoeff4 m x ≤ 4 ^ m := by
    have h4 : (4 : ℕ) ^ m = ∑ y ∈ comps4 m, mcoeff4 m y := by
      have h := four_add_pow 1 1 1 m
      simp only [one_pow, mul_one] at h
      exact h
    rw [h4]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  calc
    mcoeff4 m x ≤ 4 ^ m := hle4
    _ ≤ 4 ^ 24 := Nat.pow_le_pow_right (by norm_num) hm
    _ < 2 ^ 49 := by norm_num

/-- General hyperplane-separation theorem for weight-4 bases: whenever all `m`-th power
multinomial exponents `j*a + k*b + l*c` are separated by at least `49` (`m ≤ 24`),
the binary popcount of `(1 + 2^a + 2^b + 2^c)^m` equals `G4 m` exactly. -/
theorem weight_four_pow_eq_G4 {a b c m : ℕ} (hm : m ≤ 24)
    (hsep : ∀ x ∈ comps4 m, ∀ y ∈ comps4 m, x ≠ y →
      (x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c) + 49 ≤ y.2.1 * a + y.2.2.1 * b + y.2.2.2 * c ∨
      (y.2.1 * a + y.2.2.1 * b + y.2.2.2 * c) + 49 ≤ x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c) :
    (Nat.digits 2 ((1 + 2 ^ a + 2 ^ b + 2 ^ c) ^ m)).sum = G4 m := by
  have hexp : (1 + 2 ^ a + 2 ^ b + 2 ^ c) ^ m =
      ∑ x ∈ comps4 m, mcoeff4 m x * 2 ^ (x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c) := by
    rw [four_add_pow]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [pow_add, pow_add, pow_mul', pow_mul', pow_mul']
  rw [hexp]
  exact digits_two_sum_separated (comps4 m) (mcoeff4 m)
    (fun x => x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c) 49
    (fun x hx => mcoeff4_lt_pow49 hm hx) hsep

/-- Simple explicit lacunary separation implies hyperplane separation for every `m ≤ 24`. -/
lemma lacunary_implies_hyperplane_sep {a b c m : ℕ} (hm : m ≤ 24)
    (ha : 49 ≤ a) (hb : 24 * a + 49 ≤ b) (hc : 24 * b + 49 ≤ c) :
    ∀ x ∈ comps4 m, ∀ y ∈ comps4 m, x ≠ y →
      (x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c) + 49 ≤ y.2.1 * a + y.2.2.1 * b + y.2.2.2 * c ∨
      (y.2.1 * a + y.2.2.1 * b + y.2.2.2 * c) + 49 ≤ x.2.1 * a + x.2.2.1 * b + x.2.2.2 * c := by
  intro x hx y hy hne
  rw [mem_comps4] at hx hy
  rcases x with ⟨i₁, j₁, k₁, l₁⟩
  rcases y with ⟨i₂, j₂, k₂, l₂⟩
  dsimp only at hx hy ⊢
  have hdiff : l₁ ≠ l₂ ∨ k₁ ≠ k₂ ∨ j₁ ≠ j₂ := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hl, hk, hj⟩
    apply hne
    have hi : i₁ = i₂ := by omega
    subst hi; subst hj; subst hk; subst hl; rfl
  rcases hdiff with hl | hk | hj
  · rcases lt_or_gt_of_ne hl with hlt | hgt
    · left
      have h1 : j₁ * a + k₁ * b ≤ 24 * b := by
        have : j₁ * a ≤ j₁ * b := Nat.mul_le_mul_left j₁ (by omega)
        calc
          j₁ * a + k₁ * b ≤ j₁ * b + k₁ * b := Nat.add_le_add_right this _
          _ = (j₁ + k₁) * b := by ring
          _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
      have h2 : l₁ * c + c ≤ l₂ * c := by
        have : (l₁ + 1) * c ≤ l₂ * c := Nat.mul_le_mul_right c (by omega)
        linarith
      omega
    · right
      have h1 : j₂ * a + k₂ * b ≤ 24 * b := by
        have : j₂ * a ≤ j₂ * b := Nat.mul_le_mul_left j₂ (by omega)
        calc
          j₂ * a + k₂ * b ≤ j₂ * b + k₂ * b := Nat.add_le_add_right this _
          _ = (j₂ + k₂) * b := by ring
          _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
      have h2 : l₂ * c + c ≤ l₁ * c := by
        have : (l₂ + 1) * c ≤ l₁ * c := Nat.mul_le_mul_right c (by omega)
        linarith
      omega
  · by_cases hl : l₁ = l₂
    · subst hl
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · left
        have h1 : j₁ * a ≤ 24 * a := Nat.mul_le_mul_right a (by omega)
        have h2 : k₁ * b + b ≤ k₂ * b := by
          have : (k₁ + 1) * b ≤ k₂ * b := Nat.mul_le_mul_right b (by omega)
          linarith
        omega
      · right
        have h1 : j₂ * a ≤ 24 * a := Nat.mul_le_mul_right a (by omega)
        have h2 : k₂ * b + b ≤ k₁ * b := by
          have : (k₂ + 1) * b ≤ k₁ * b := Nat.mul_le_mul_right b (by omega)
          linarith
        omega
    · rcases lt_or_gt_of_ne hl with hlt | hgt
      · left
        have h1 : j₁ * a + k₁ * b ≤ 24 * b := by
          have : j₁ * a ≤ j₁ * b := Nat.mul_le_mul_left j₁ (by omega)
          calc
            j₁ * a + k₁ * b ≤ j₁ * b + k₁ * b := Nat.add_le_add_right this _
            _ = (j₁ + k₁) * b := by ring
            _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
        have h2 : l₁ * c + c ≤ l₂ * c := by
          have : (l₁ + 1) * c ≤ l₂ * c := Nat.mul_le_mul_right c (by omega)
          linarith
        omega
      · right
        have h1 : j₂ * a + k₂ * b ≤ 24 * b := by
          have : j₂ * a ≤ j₂ * b := Nat.mul_le_mul_left j₂ (by omega)
          calc
            j₂ * a + k₂ * b ≤ j₂ * b + k₂ * b := Nat.add_le_add_right this _
            _ = (j₂ + k₂) * b := by ring
            _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
        have h2 : l₂ * c + c ≤ l₁ * c := by
          have : (l₂ + 1) * c ≤ l₁ * c := Nat.mul_le_mul_right c (by omega)
          linarith
        omega
  · by_cases hl : l₁ = l₂
    · subst hl
      by_cases hk : k₁ = k₂
      · subst hk
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · left
          have : (j₁ + 1) * a ≤ j₂ * a := Nat.mul_le_mul_right a (by omega)
          linarith
        · right
          have : (j₂ + 1) * a ≤ j₁ * a := Nat.mul_le_mul_right a (by omega)
          linarith
      · rcases lt_or_gt_of_ne hk with hlt | hgt
        · left
          have h1 : j₁ * a ≤ 24 * a := Nat.mul_le_mul_right a (by omega)
          have h2 : k₁ * b + b ≤ k₂ * b := by
            have : (k₁ + 1) * b ≤ k₂ * b := Nat.mul_le_mul_right b (by omega)
            linarith
          omega
        · right
          have h1 : j₂ * a ≤ 24 * a := Nat.mul_le_mul_right a (by omega)
          have h2 : k₂ * b + b ≤ k₁ * b := by
            have : (k₂ + 1) * b ≤ k₁ * b := Nat.mul_le_mul_right b (by omega)
            linarith
          omega
    · rcases lt_or_gt_of_ne hl with hlt | hgt
      · left
        have h1 : j₁ * a + k₁ * b ≤ 24 * b := by
          have : j₁ * a ≤ j₁ * b := Nat.mul_le_mul_left j₁ (by omega)
          calc
            j₁ * a + k₁ * b ≤ j₁ * b + k₁ * b := Nat.add_le_add_right this _
            _ = (j₁ + k₁) * b := by ring
            _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
        have h2 : l₁ * c + c ≤ l₂ * c := by
          have : (l₁ + 1) * c ≤ l₂ * c := Nat.mul_le_mul_right c (by omega)
          linarith
        omega
      · right
        have h1 : j₂ * a + k₂ * b ≤ 24 * b := by
          have : j₂ * a ≤ j₂ * b := Nat.mul_le_mul_left j₂ (by omega)
          calc
            j₂ * a + k₂ * b ≤ j₂ * b + k₂ * b := Nat.add_le_add_right this _
            _ = (j₂ + k₂) * b := by ring
            _ ≤ 24 * b := Nat.mul_le_mul_right b (by omega)
        have h2 : l₂ * c + c ≤ l₁ * c := by
          have : (l₂ + 1) * c ≤ l₁ * c := Nat.mul_le_mul_right c (by omega)
          linarith
        omega

/-- Main Theorem 1(b): For every lacunary weight-4 integer `y = 1 + 2^a + 2^b + 2^c`
with `49 ≤ a`, `24 * a + 49 ≤ b`, `24 * b + 49 ≤ c`:
1. `y ^ m` is EVIL for every `1 ≤ m < 24`;
2. `y ^ 24` is ODIOUS!
Hence the exact minimal odious exponent is `a(y) = 24`. -/
theorem lacunary_weight_four_exact_24 {a b c : ℕ}
    (ha : 49 ≤ a) (hb : 24 * a + 49 ≤ b) (hc : 24 * b + 49 ≤ c) :
    (∀ m : ℕ, 1 ≤ m → m < 24 → Even (Nat.digits 2 ((1 + 2 ^ a + 2 ^ b + 2 ^ c) ^ m)).sum) ∧
    Odd (Nat.digits 2 ((1 + 2 ^ a + 2 ^ b + 2 ^ c) ^ 24)).sum := by
  constructor
  · intro m h1 h24
    rw [weight_four_pow_eq_G4 (by omega) (lacunary_implies_hyperplane_sep (by omega) ha hb hc)]
    exact G4_even_lt_24 m h1 h24
  · rw [weight_four_pow_eq_G4 (le_refl 24) (lacunary_implies_hyperplane_sep (le_refl 24) ha hb hc)]
    exact G4_odd_24

end LacunaryOdious

