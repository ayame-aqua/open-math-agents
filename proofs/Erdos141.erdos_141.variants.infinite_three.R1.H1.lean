import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R1

-- Step Erdos141.erdos_141.variants.infinite_three.R1.H1: hypothesis H1 of reduction Erdos141.erdos_141.variants.infinite_three.R1
-- Credit: @ayame-aqua

private lemma infinite_primes : Set.Infinite {n : ℕ | Nat.Prime n} := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, by omega⟩

private lemma nth_prime_succ_of_gap {a p q : ℕ}
    (ha : Nat.nth Nat.Prime a = p) (hq : Nat.Prime q) (hpq : p < q)
    (hgap : ∀ m : ℕ, p < m → m < q → ¬ Nat.Prime m) :
    Nat.nth Nat.Prime (a + 1) = q := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono infinite_primes
  have hlt : p < Nat.nth Nat.Prime (a + 1) := by
    rw [← ha]
    exact hmono (by omega : a < a + 1)
  have hrp : Nat.Prime (Nat.nth Nat.Prime (a + 1)) :=
    Nat.nth_mem_of_ne_zero (by omega)
  have hqr : q ≤ Nat.nth Nat.Prime (a + 1) := by
    by_contra h
    push_neg at h
    exact hgap (Nat.nth Nat.Prime (a + 1)) hlt h hrp
  have hb : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hab : a < Nat.count Nat.Prime q := by
    rw [← hmono.lt_iff_lt, ha, hb]
    exact hpq
  have hrq : Nat.nth Nat.Prime (a + 1) ≤ q := by
    rw [← hb]
    exact hmono.monotone (by omega : a + 1 ≤ Nat.count Nat.Prime q)
  exact le_antisymm hrq hqr

private lemma mem_consec_ap3 {p k : ℕ} (hk : 0 < k)
    (hp : Nat.Prime p) (hp1 : Nat.Prime (p + 6 * k)) (hp2 : Nat.Prime (p + 12 * k))
    (hgap1 : ∀ m : ℕ, p < m → m < p + 6 * k → ¬ Nat.Prime m)
    (hgap2 : ∀ m : ℕ, p + 6 * k < m → m < p + 12 * k → ¬ Nat.Prime m) :
    ({p, p + 6 * k, p + 12 * k} : Set ℕ) ∈ Erdos141.consecutivePrimeArithmeticProgressions 3 := by
  have h1 : p ≠ p + 6 * k := by omega
  have h2 : p ≠ p + 12 * k := by omega
  have h3 : p + 6 * k ≠ p + 12 * k := by omega
  have hcard : ENat.card ({p, p + 6 * k, p + 12 * k} : Set ℕ) = ((3 : ℕ) : ℕ∞) := by
    have hset : ({p, p + 6 * k, p + 12 * k} : Set ℕ) =
        (({p, p + 6 * k, p + 12 * k} : Finset ℕ) : Set ℕ) := by
      simp
    rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    norm_num
  constructor
  · refine ⟨p, 6 * k, hcard, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Nat.cast_lt,
      smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; omega
      · right; left; omega
      · right; right; omega
  · set a := Nat.count Nat.Prime p
    have ha0 : Nat.nth Nat.Prime a = p := Nat.nth_count hp
    have ha1 : Nat.nth Nat.Prime (a + 1) = p + 6 * k :=
      nth_prime_succ_of_gap ha0 hp1 (by omega) hgap1
    have ha2 : Nat.nth Nat.Prime (a + 2) = p + 12 * k :=
      nth_prime_succ_of_gap ha1 hp2 (by omega) hgap2
    refine ⟨a, hcard, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Nat.cast_lt]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simpa using ha0⟩
      · exact ⟨1, by omega, by simpa using ha1⟩
      · exact ⟨2, by omega, by simpa using ha2⟩
    · rintro ⟨n, hn, rfl⟩
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; simpa using ha0
      · right; left; simpa using ha1
      · right; right; simpa using ha2

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.H1 := by
  intro hH hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove (hfin.image (fun s : Set ℕ => sInf s))
  obtain ⟨p, k, hNp, _, hk, hp, hp1, hp2, hgap1, hgap2⟩ := hH (M + 1)
  have hmem : ({p, p + 6 * k, p + 12 * k} : Set ℕ) ∈
      Erdos141.consecutivePrimeArithmeticProgressions 3 :=
    mem_consec_ap3 hk hp hp1 hp2 hgap1 hgap2
  have hinf_eq : sInf ({p, p + 6 * k, p + 12 * k} : Set ℕ) = p := by
    refine le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨p, by simp⟩ ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hp_le : p ≤ M := hM ⟨{p, p + 6 * k, p + 12 * k}, hmem, hinf_eq⟩
  omega
