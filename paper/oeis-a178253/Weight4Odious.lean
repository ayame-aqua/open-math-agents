import Mathlib

/-!
# Unconditional Classification of Weight-4 Bases with `y ≢ 1 (mod 8)` (OEIS A178253)

Standalone Lean 4 formalization of Theorem 3 (`thm:w4-uncond`) for the paper:
"Odious Powers of Evil Numbers: Lacunary Asymptotics and Mechanized Classification of Weight-4 Bases"

Proves unconditionally, with zero `sorry` and standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), that every positive weight-4 integer
`x = 2^r * y` with odd part `y % 8 ≠ 1` (covering 75% of all odd weight-4 bases,
including `y = 15`) possesses a positive integer exponent `m` such that `x ^ m` is odious.
-/

namespace Weight4Odious

lemma digits_two_mul_two {n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rw [Nat.digits_base_mul (by norm_num) hn, List.sum_cons, zero_add]

lemma digits_two_pow_mul {r n : ℕ} (hn : 0 < n) :
    (Nat.digits 2 (2 ^ r * n)).sum = (Nat.digits 2 n).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_two_mul_two (by positivity), ih]

lemma digits_two_one_add_two_mul {n : ℕ} :
    (Nat.digits 2 (1 + 2 * n)).sum = 1 + (Nat.digits 2 n).sum := by
  rw [Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl (by norm_num))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

lemma digits_two_one_add_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (Nat.digits 2 (1 + 2 ^ k * n)).sum = 1 + (Nat.digits 2 n).sum := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [add_comm k' 1, pow_add, pow_one, mul_assoc, digits_two_one_add_two_mul,
    digits_two_pow_mul hn]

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

private lemma decomp_weight_one (k : ℕ) (hk : (Nat.digits 2 k).sum = 1) :
    ∃ b : ℕ, k = 2 ^ b := by
  induction k using Nat.strong_induction_on with
  | h m ihm =>
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hm_eq : m = 2 * t := by omega
      have ht_pos : 0 < t := by omega
      rw [hm_eq, digits_two_mul_two ht_pos] at hk
      obtain ⟨b, rfl⟩ := ihm t (by omega) hk
      exact ⟨b + 1, by rw [hm_eq, pow_succ']⟩
    · have hm_eq : m = 1 + 2 * t := by omega
      rw [hm_eq, digits_two_one_add_two_mul] at hk
      have ht0 : (Nat.digits 2 t).sum = 0 := by omega
      have hteq : t = 0 := by
        by_contra htne
        have hdne : Nat.digits 2 t ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr htne
        have hlast : (Nat.digits 2 t).getLast hdne ≠ 0 := Nat.getLast_digit_ne_zero 2 htne
        have hle : (Nat.digits 2 t).getLast hdne ≤ (Nat.digits 2 t).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hdne)
        omega
      subst hteq
      exact ⟨0, by omega⟩

lemma decomp_weight_two (x : ℕ) (hx : (Nat.digits 2 x).sum = 2) :
    ∃ r a : ℕ, 1 ≤ a ∧ x = 2 ^ r * (1 + 2 ^ a) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : x = 2 * k := by omega
      have hk_pos : 0 < k := by omega
      rw [hk_eq, digits_two_mul_two hk_pos] at hx
      obtain ⟨r, a, ha, hkr⟩ := ih k (by omega) hx
      exact ⟨r + 1, a, ha, by rw [hk_eq, hkr]; ring⟩
    · have hk_eq : x = 1 + 2 * k := by omega
      rw [hk_eq, digits_two_one_add_two_mul] at hx
      have hk1 : (Nat.digits 2 k).sum = 1 := by omega
      obtain ⟨b, rfl⟩ := decomp_weight_one k hk1
      refine ⟨0, b + 1, by omega, ?_⟩
      rw [pow_zero, one_mul, pow_succ']
      omega

lemma exists_odd_mul_two_pow :
    ∀ x : ℕ, 0 < x → ∃ r y : ℕ, Odd y ∧ x = 2 ^ r * y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | hodd
    · have hk_pos : 0 < k := by omega
      have hk_lt : k < x := by omega
      obtain ⟨r, y, hy, rfl⟩ := ih k hk_lt hk_pos
      refine ⟨r + 1, y, hy, ?_⟩
      rw [hk, pow_succ']
      ring
    · exact ⟨0, x, hodd, by simp⟩

lemma digits_split_pow {n k : ℕ} :
    (Nat.digits 2 n).sum = (Nat.digits 2 (n % 2 ^ k)).sum + (Nat.digits 2 (n / 2 ^ k)).sum := by
  rcases eq_or_ne (n / 2 ^ k) 0 with h0 | hpos
  · have hlt : n < 2 ^ k := (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
    rw [h0, Nat.mod_eq_of_lt hlt]
    simp
  · have heq : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := (Nat.mod_add_div n (2 ^ k)).symm
    conv_lhs => rw [heq]
    exact digits_two_add_pow_of_lt
      (Nat.mod_lt n (by positivity)) (Nat.pos_of_ne_zero hpos)

private def pop4 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)

lemma pop4_eq (n : ℕ) (hn : n < 16) : pop4 n = (Nat.digits 2 n).sum := by
  have : ∀ k < 16, pop4 k = (Nat.digits 2 k).sum := by decide
  exact this n hn

private def pop16 (n : ℕ) : ℕ :=
  pop4 (n % 16) + pop4 ((n / 16) % 16) + pop4 ((n / 256) % 16) + pop4 ((n / 4096) % 16)

lemma pop16_eq (n : ℕ) (hn : n < 65536) : pop16 n = (Nat.digits 2 n).sum := by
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

lemma popChunks_eq : ∀ fuel n s, popChunks fuel n = some s → s = (Nat.digits 2 n).sum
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

private def checkOdd (fuel n : ℕ) : Bool :=
  match popChunks fuel n with
  | some s => s % 2 == 1
  | none => false

lemma odd_of_checkOdd {fuel n : ℕ} (h : checkOdd fuel n = true) :
    Odd (Nat.digits 2 n).sum := by
  unfold checkOdd at h
  cases hpc : popChunks fuel n with
  | none => simp [hpc] at h
  | some s =>
    simp [hpc] at h
    rw [← popChunks_eq fuel n s hpc]
    exact Nat.odd_iff.mpr h

private def polyEval (P : List ℕ) (X : ℕ) : ℕ :=
  P.foldr (fun c acc => c + X * acc) 0

private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => (a + b) :: polyAdd P Q

private def polyScale (a : ℕ) (P : List ℕ) : List ℕ :=
  P.map (fun c => a * c)

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: P, Q => polyAdd (polyScale a Q) (0 :: polyMul P Q)

private def polyPow (P : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => polyMul P (polyPow P m)

lemma polyEval_add : ∀ P Q X, polyEval (polyAdd P Q) X = polyEval P X + polyEval Q X
  | [], Q, X => by simp [polyAdd, polyEval]
  | a :: P, [], X => by simp [polyAdd, polyEval]
  | a :: P, b :: Q, X => by
    simp only [polyAdd, polyEval, List.foldr_cons]
    have ih := polyEval_add P Q X
    simp only [polyEval] at ih
    rw [ih]; ring

lemma polyEval_scale : ∀ a P X, polyEval (polyScale a P) X = a * polyEval P X
  | a, [], X => by simp [polyScale, polyEval]
  | a, b :: P, X => by
    have ih := polyEval_scale a P X
    simp only [polyScale, List.map_cons, polyEval, List.foldr_cons] at ih ⊢
    rw [ih]; ring

lemma polyEval_mul : ∀ P Q X, polyEval (polyMul P Q) X = polyEval P X * polyEval Q X
  | [], Q, X => by simp [polyMul, polyEval]
  | a :: P, Q, X => by
    simp only [polyMul, polyEval_add, polyEval_scale]
    have hcons : polyEval (0 :: polyMul P Q) X = X * polyEval (polyMul P Q) X := by
      simp [polyEval]
    rw [hcons, polyEval_mul P Q X]
    simp only [polyEval, List.foldr_cons]
    ring

lemma polyEval_pow : ∀ P m X, polyEval (polyPow P m) X = (polyEval P X) ^ m
  | P, 0, X => by simp [polyPow, polyEval]
  | P, m + 1, X => by
    rw [polyPow, polyEval_mul, polyEval_pow P m X, pow_succ']

private def popPolyAux (t0 prevC gap : ℕ) : List ℕ → Option ℕ
  | [] => popChunks 80 prevC
  | 0 :: rest => popPolyAux t0 prevC (gap + 1) rest
  | (c + 1) :: rest =>
    if prevC = 0 then
      popPolyAux t0 (c + 1) 1 rest
    else if prevC < 2 ^ (min 200 (gap * t0)) then
      match popChunks 80 prevC, popPolyAux t0 (c + 1) 1 rest with
      | some s1, some s2 => some (s1 + s2)
      | _, _ => none
    else none

lemma popPolyAux_eq : ∀ (L : List ℕ) (t0 prevC gap t s : ℕ),
    t0 ≤ t → popPolyAux t0 prevC gap L = some s →
    s = (Nat.digits 2 (prevC + 2 ^ (gap * t) * polyEval L (2 ^ t))).sum
  | [], t0, prevC, gap, t, s, _, h => by
    simp only [popPolyAux] at h
    simp only [polyEval, List.foldr_nil, mul_zero, add_zero]
    exact popChunks_eq 80 prevC s h
  | 0 :: rest, t0, prevC, gap, t, s, ht, h => by
    simp only [popPolyAux] at h
    have ih := popPolyAux_eq rest t0 prevC (gap + 1) t s ht h
    have heq : prevC + 2 ^ (gap * t) * polyEval (0 :: rest) (2 ^ t) =
        prevC + 2 ^ ((gap + 1) * t) * polyEval rest (2 ^ t) := by
      simp only [polyEval, List.foldr_cons, zero_add, add_mul, one_mul, pow_add]
      ring
    rwa [heq]
  | (c + 1) :: rest, t0, prevC, gap, t, s, ht, h => by
    simp only [popPolyAux] at h
    have hpos : 0 < polyEval ((c + 1) :: rest) (2 ^ t) := by
      simp only [polyEval, List.foldr_cons]
      omega
    have hrewrite : polyEval ((c + 1) :: rest) (2 ^ t) =
        (c + 1) + 2 ^ (1 * t) * polyEval rest (2 ^ t) := by
      simp only [polyEval, List.foldr_cons, one_mul]
    split_ifs at h with h0 hlt
    · subst h0
      have ih := popPolyAux_eq rest t0 (c + 1) 1 t s ht h
      rw [zero_add, digits_two_pow_mul hpos, hrewrite]
      exact ih
    · cases h1 : popChunks 80 prevC with
      | none => simp [h1] at h
      | some s1 =>
        cases h2 : popPolyAux t0 (c + 1) 1 rest with
        | none => simp [h1, h2] at h
        | some s2 =>
          simp [h1, h2] at h
          have hs1 := popChunks_eq 80 prevC s1 h1
          have hs2 := popPolyAux_eq rest t0 (c + 1) 1 t s2 ht h2
          have hlt' : prevC < 2 ^ (gap * t) := lt_of_lt_of_le hlt
            (Nat.pow_le_pow_right (by norm_num)
              (le_trans (min_le_right _ _) (Nat.mul_le_mul_left gap ht)))
          rw [digits_two_add_pow_of_lt hlt' hpos, hrewrite,
            ← hs1, ← hs2, ← h]

private def checkPolyRay (P : List ℕ) (m t0 : ℕ) : Bool :=
  (0 < m) && match popPolyAux t0 0 0 (polyPow P m) with
    | some s => s % 2 == 1
    | none => false

private def checkRayTail (fuel : ℕ) (P : List ℕ) (start : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => (0 < m) && checkOdd fuel ((polyEval P (2 ^ start)) ^ m) &&
      checkRayTail fuel P (start + 1) ms

lemma odd_of_checkRayTail {fuel : ℕ} {P : List ℕ} :
    ∀ (ms : List ℕ) (start t : ℕ),
      start ≤ t → t < start + ms.length →
      checkRayTail fuel P start ms = true →
      ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((polyEval P (2 ^ t)) ^ m)).sum
  | [], start, t, h1, h2, _ => by simp at h2; omega
  | m :: ms, start, t, h1, h2, hchk => by
    simp only [checkRayTail, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨m, hchk.1.1, odd_of_checkOdd hchk.1.2⟩
    · exact odd_of_checkRayTail ms (start + 1) t (by omega)
        (by simp only [List.length_cons] at h2; omega) hchk.2

private def checkRayFull (fuel : ℕ) (P : List ℕ) (m t0 start : ℕ) (ms : List ℕ) : Bool :=
  (start + ms.length == t0) && checkPolyRay P m t0 && checkRayTail fuel P start ms

lemma odd_of_checkRayFull {fuel : ℕ} {P : List ℕ} {m t0 start t : ℕ} {ms : List ℕ}
    (hstart : start ≤ t) (hchk : checkRayFull fuel P m t0 start ms = true) :
    ∃ m' : ℕ, 0 < m' ∧ Odd (Nat.digits 2 ((polyEval P (2 ^ t)) ^ m')).sum := by
  simp only [checkRayFull, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hray⟩, htail⟩
  by_cases ht : t0 ≤ t
  · simp only [checkPolyRay, Bool.and_eq_true, decide_eq_true_eq] at hray
    rcases hray with ⟨hm, hpop⟩
    cases hp : popPolyAux t0 0 0 (polyPow P m) with
    | none => simp [hp] at hpop
    | some s =>
      simp [hp] at hpop
      have hs := popPolyAux_eq (polyPow P m) t0 0 0 t s ht hp
      simp only [zero_mul, pow_zero, one_mul, zero_add, polyEval_pow] at hs
      exact ⟨m, hm, hs ▸ Nat.odd_iff.mpr hpop⟩
  · exact odd_of_checkRayTail ms start t hstart (by omega) htail

private def evalBlocks : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(c, _)] => c
  | (c, s) :: rest => c + 2 ^ s * evalBlocks rest

private def blocksSep : List (ℕ × ℕ) → Prop
  | [] => True
  | [(c, _)] => 0 < c
  | (c, s) :: rest => c < 2 ^ s ∧ blocksSep rest

lemma evalBlocks_pos : ∀ L, L ≠ [] → blocksSep L → 0 < evalBlocks L
  | [], hne, _ => (hne rfl).elim
  | [(_, _)], _, hsep => hsep
  | (_, s) :: b :: rest, _, hsep => by
    have ih := evalBlocks_pos (b :: rest) (List.cons_ne_nil _ _) hsep.2
    simp only [evalBlocks]
    have hmul : 0 < 2 ^ s * evalBlocks (b :: rest) := Nat.mul_pos (by positivity) ih
    omega

lemma digits_two_evalBlocks : ∀ L, blocksSep L →
    (Nat.digits 2 (evalBlocks L)).sum = (L.map (fun p => (Nat.digits 2 p.1).sum)).sum
  | [], _ => by simp [evalBlocks]
  | [(_, _)], _ => by simp [evalBlocks]
  | (c, s) :: b :: rest, hsep => by
    have hpos := evalBlocks_pos (b :: rest) (List.cons_ne_nil _ _) hsep.2
    have ih := digits_two_evalBlocks (b :: rest) hsep.2
    change (Nat.digits 2 (c + 2 ^ s * evalBlocks (b :: rest))).sum =
      (Nat.digits 2 c).sum + ((b :: rest).map (fun p => (Nat.digits 2 p.1).sum)).sum
    rw [digits_two_add_pow_of_lt hsep.1 hpos, ih]

-- End verification engine

namespace W4_3

lemma decomp_mod4_eq3 {y : ℕ} (hmod : y % 4 = 3) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ b c : ℕ, 2 ≤ b ∧ b < c ∧ y = 3 + 2 ^ b + 2 ^ c := by
  have hq_pos : 0 < y / 4 := by
    by_contra h
    have hy3 : y = 3 := by omega
    rw [hy3] at hsum
    have h3 : (Nat.digits 2 3).sum = 2 := by decide
    omega
  have hy_eq : y = 3 + 2 ^ 2 * (y / 4) := by omega
  have hsum_q : (Nat.digits 2 (y / 4)).sum = 2 := by
    have h3 : (Nat.digits 2 3).sum = 2 := by decide
    rw [hy_eq, digits_two_add_pow_of_lt (by norm_num) hq_pos, h3] at hsum
    omega
  obtain ⟨r, a, ha, hq⟩ := decomp_weight_two (y / 4) hsum_q
  refine ⟨r + 2, r + 2 + a, by omega, by omega, ?_⟩
  rw [hy_eq, hq]
  simp only [pow_add]
  ring

private lemma case_b2 (c : ℕ) (hc : 4 ≤ c) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ 2 + 2 ^ c) ^ m)).sum := by
  rcases eq_or_lt_of_le hc with rfl | hc5
  · exact ⟨2, by norm_num, odd_of_checkOdd (fuel := 10) (by decide)⟩
  · obtain ⟨cp, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ c by omega)
    refine ⟨2, by norm_num, ?_⟩
    have heq : (3 + 2 ^ 2 + 2 ^ (cp + 5)) ^ 2 =
        1 + 2 ^ 4 * (1 + 2 ^ 1 * (1 + 2 ^ (cp + 1) * (1 + 2 ^ 1 *
          (1 + 2 ^ 1 * (1 + 2 ^ (cp + 2) * 1))))) := by
      simp only [pow_add]
      ring
    rw [heq]
    repeat rw [digits_two_one_add_pow (by omega) (by positivity)]
    have h1 : (Nat.digits 2 1).sum = 1 := by decide
    rw [h1]
    exact ⟨3, by norm_num⟩

private lemma case_c_ge_2b (b c : ℕ) (hb : 3 ≤ b) (hbc : 2 * b ≤ c) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨cp, rfl⟩ := Nat.exists_eq_add_of_le hbc
  refine ⟨2, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (bp + 3) + 2 ^ (2 * (bp + 3) + cp)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (bp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 1) *
        (1 + 2 ^ (cp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 2) *
          (1 + 2 ^ (bp + cp + 2) * 1))))))) := by
    simp only [two_mul, pow_add]
    ring
  rw [heq]
  repeat rw [digits_two_one_add_pow (by omega) (by positivity)]
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [h1]
  exact ⟨4, by norm_num⟩

private lemma case_middle (b c : ℕ) (h1 : b + 2 ≤ c) (h2 : c + 3 ≤ 2 * b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d2, hd2⟩ := Nat.exists_eq_add_of_le h2
  have hb_eq : b = d1 + d2 + 5 := by omega
  subst hb_eq
  refine ⟨2, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (d1 + d2 + 5) + 2 ^ (d1 + d2 + 5 + 2 + d1)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (d1 + d2 + 3) * (1 + 2 ^ 1 * (1 + 2 ^ (d1 + 1) *
        (1 + 2 ^ 1 * (1 + 2 ^ (d2 + 1) * (1 + 2 ^ (d1 + 3) *
          (1 + 2 ^ (d1 + 1) * 1))))))) := by
    simp only [pow_add]
    ring
  rw [heq]
  repeat rw [digits_two_one_add_pow (by omega) (by positivity)]
  have hdig1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [hdig1]
  exact ⟨4, by norm_num⟩

private lemma case_c_eq_2b_sub1 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (2 * b - 1)) ^ m)).sum := by
  obtain ⟨bp, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsub : 2 * (bp + 3) - 1 = 2 * bp + 5 := by omega
  rw [hsub]
  refine ⟨2, by norm_num, ?_⟩
  have heq : (3 + 2 ^ (bp + 3) + 2 ^ (2 * bp + 5)) ^ 2 =
      1 + 2 ^ 3 * (1 + 2 ^ (bp + 1) * (1 + 2 ^ 1 * (1 + 2 ^ (bp + 3) *
        (1 + 2 ^ (bp + 1) * (1 + 2 ^ (bp + 1) * 1))))) := by
    simp only [two_mul, pow_add]
    ring
  rw [heq]
  repeat rw [digits_two_one_add_pow (by omega) (by positivity)]
  have h1 : (Nat.digits 2 1).sum = 1 := by decide
  rw [h1]
  exact ⟨3, by norm_num⟩

private lemma case_c_eq_2b_sub2 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (2 * b - 2)) ^ m)).sum := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ 2 * b - 2 = 2 * t := ⟨b - 1, by omega, by omega⟩
  rw [ht2, ht1]
  have heq : 3 + 2 ^ (t + 1) + 2 ^ (2 * t) = polyEval [3, 2, 1] (2 ^ t) := by
    simp [polyEval, pow_add, pow_mul']; ring
  rw [heq]
  exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 6) (start := 2) (ms := [5, 4, 6, 6]) (by omega) (by decide)

private lemma case_c_eq_b_add1 (b : ℕ) (hb : 3 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((3 + 2 ^ b + 2 ^ (b + 1)) ^ m)).sum := by
  have heq : 3 + 2 ^ b + 2 ^ (b + 1) = polyEval [3, 3] (2 ^ b) := by
    simp [polyEval, pow_add]; ring
  rw [heq]
  exact odd_of_checkRayFull (fuel := 80) (m := 14) (t0 := 34) (start := 3) (ms := [5, 2, 3, 3, 7, 4, 6, 5, 6, 6, 6, 7, 8, 9, 10, 9, 12, 9, 10, 11, 12, 11, 11, 14, 14, 17, 14, 14, 13, 14, 15]) (by omega) (by decide)

lemma all_mod4_eq3 {y : ℕ} (hmod : y % 4 = 3) (hsum : (Nat.digits 2 y).sum = 4) (hne15 : y ≠ 15) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
  obtain ⟨b, c, hb2, hbc, rfl⟩ := decomp_mod4_eq3 hmod hsum
  rcases eq_or_lt_of_le hb2 with rfl | hb3
  · have hc4 : 4 ≤ c := by
      by_contra h
      have hc3 : c = 3 := by omega
      subst hc3
      exact hne15 (by norm_num)
    exact case_b2 c hc4
  · by_cases hge : 2 * b ≤ c
    · exact case_c_ge_2b b c hb3 hge
    · by_cases hsub1 : c = 2 * b - 1
      · rw [hsub1]; exact case_c_eq_2b_sub1 b hb3
      · by_cases hsub2 : c = 2 * b - 2
        · rw [hsub2]; exact case_c_eq_2b_sub2 b hb3
        · by_cases hadd1 : c = b + 1
          · rw [hadd1]; exact case_c_eq_b_add1 b hb3
          · exact case_middle b c (by omega) (by omega)

end W4_3

namespace W4_5

lemma decomp_mod8_eq5 {y : ℕ} (hmod : y % 8 = 5) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ b c : ℕ, 3 ≤ b ∧ b < c ∧ y = 5 + 2 ^ b + 2 ^ c := by
  have hq_pos : 0 < y / 8 := by
    by_contra h
    have hy5 : y = 5 := by omega
    rw [hy5] at hsum
    have h5 : (Nat.digits 2 5).sum = 2 := by decide
    omega
  have hy_eq : y = 5 + 2 ^ 3 * (y / 8) := by omega
  have hsum_q : (Nat.digits 2 (y / 8)).sum = 2 := by
    have h5 : (Nat.digits 2 5).sum = 2 := by decide
    rw [hy_eq, digits_two_add_pow_of_lt (by norm_num) hq_pos, h5] at hsum
    omega
  obtain ⟨r, a, ha, hq⟩ := decomp_weight_two (y / 8) hsum_q
  refine ⟨r + 3, r + 3 + a, by omega, by omega, ?_⟩
  rw [hy_eq, hq]
  simp only [pow_add]
  ring

private lemma chamber_C1 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (u + 10) + 2 ^ (4 * u + v + 41)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (u + 10) + 2 ^ (4 * u + v + 41)) ^ 4 =
      evalBlocks [(625, u + 10), (500, u + 10), (150, u + 10), (20, u + 10), (1, v + 1), (500, u + 10), (300, u + 10), (60, u + 10), (4, u + v + 11), (150, u + 10), (60, u + 10), (6, 2 * u + v + 21), (20, u + 10), (4, 3 * u + v + 31), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 11) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 21) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 10) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 31) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma chamber_C2 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (u + v + 14) + 2 ^ (4 * u + 3 * v + 47)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (u + v + 14) + 2 ^ (4 * u + 3 * v + 47)) ^ 4 =
      evalBlocks [(625, u + v + 14), (500, u + v + 14), (150, u + v + 14), (20, u + 5), (500, v + 9), (1, u + 5), (300, u + v + 14), (60, u + v + 14), (4, u + 5), (150, u + v + 14), (60, u + v + 14), (6, 2 * u + v + 19), (20, u + v + 14), (4, 3 * u + 2 * v + 33), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 19) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 33) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma chamber_C3 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (u + v + 17) + 2 ^ (3 * u + 2 * v + 42)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (u + v + 17) + 2 ^ (3 * u + 2 * v + 42)) ^ 4 =
      evalBlocks [(625, u + v + 17), (500, u + v + 17), (150, u + 8), (500, v + 9), (20, u + 8), (300, v + 9), (1, u + 8), (60, u + 8), (150, v + 9), (4, u + 8), (60, u + v + 17), (6, u + 8), (20, u + v + 17), (4, 2 * u + v + 25), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 17) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 17) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 17) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 17) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 25) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma chamber_C4 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (u + 2 * v + 23) + 2 ^ (2 * u + 3 * v + 37)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (u + 2 * v + 23) + 2 ^ (2 * u + 3 * v + 37)) ^ 4 =
      evalBlocks [(625, u + 2 * v + 23), (500, u + v + 14), (500, v + 9), (150, u + v + 14), (300, v + 9), (20, u + 5), (150, v + 9), (60, v + 9), (1, u + 5), (60, v + 9), (4, u + 5), (20, v + 9), (6, u + v + 14), (4, u + v + 14), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 23) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma chamber_C5 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (2 * u + 3 * v + 26) + 2 ^ (3 * u + 4 * v + 35)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (2 * u + 3 * v + 26) + 2 ^ (3 * u + 4 * v + 35)) ^ 4 =
      evalBlocks [(625, 2 * u + 3 * v + 26), (500, u + v + 9), (500, u + 2 * v + 17), (150, u + v + 9), (300, u + v + 9), (150, v + 8), (20, u + v + 9), (60, u + v + 9), (60, v + 8), (1, u + 1), (20, v + 8), (4, u + v + 9), (6, u + v + 9), (4, u + v + 9), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 26) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 17) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma chamber_C6 (u v : ℕ) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ (3 * u + v + 32) + 2 ^ (4 * u + v + 41)) ^ m)).sum := by
  refine ⟨4, by norm_num, ?_⟩
  have heq : (5 + 2 ^ (3 * u + v + 32) + 2 ^ (4 * u + v + 41)) ^ 4 =
      evalBlocks [(625, 3 * u + v + 32), (500, u + 9), (500, 2 * u + v + 23), (150, u + 9), (300, u + 9), (150, u + v + 14), (20, u + 9), (60, u + 9), (60, u + 9), (20, v + 5), (1, u + 9), (4, u + 9), (6, u + 9), (4, u + 9), (1, 0)] := by
    simp only [evalBlocks, pow_add, pow_mul']
    ring
  rw [heq, digits_two_evalBlocks]
  · simp only [List.map_cons, List.map_nil]
    exact Nat.odd_iff.mpr (by decide)
  · simp only [blocksSep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · exact lt_of_lt_of_le (by norm_num : 625 < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 500 < 2 ^ 23) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 300 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 150 < 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 60 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 20 < 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 6 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (by norm_num : 4 < 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma strip_small_b {b c : ℕ} (hb3 : 3 ≤ b) (hb9 : b ≤ 9) (hbc : b < c) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : 5 + 2 ^ 3 + 2 ^ c = polyEval [13, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 7) (t0 := 26) (start := 4) (ms := [2, 3, 2, 4, 4, 5, 3, 5, 4, 6, 6, 5, 5, 9, 5, 7, 7, 8, 10, 7, 7, 8]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 4 + 2 ^ c = polyEval [21, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 14) (start := 5) (ms := [4, 2, 2, 5, 3, 5, 3, 6, 3]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 5 + 2 ^ c = polyEval [37, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 16) (start := 6) (ms := [2, 3, 3, 2, 3, 4, 5, 4, 3, 3]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 6 + 2 ^ c = polyEval [69, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 25) (start := 7) (ms := [2, 2, 2, 4, 2, 3, 3, 4, 4, 6, 3, 4, 5, 6, 4, 7, 4, 4]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 7 + 2 ^ c = polyEval [133, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 8) (t0 := 57) (start := 8) (ms := [2, 2, 4, 2, 3, 2, 4, 3, 4, 4, 3, 4, 3, 4, 4, 4, 4, 8, 4, 6, 9, 5, 6, 5, 5, 5, 10, 5, 10, 8, 7, 6, 8, 6, 8, 7, 8, 7, 7, 9, 7, 8, 9, 10, 8, 13, 8, 8, 8]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 8 + 2 ^ c = polyEval [261, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 33) (start := 9) (ms := [2, 2, 4, 6, 2, 4, 2, 7, 4, 3, 4, 5, 3, 4, 3, 5, 4, 4, 4, 5, 4, 5, 4, 4]) (by omega) (by decide)
  · have heq : 5 + 2 ^ 9 + 2 ^ c = polyEval [517, 1] (2 ^ c) := by simp only [polyEval, List.foldr_cons, List.foldr_nil]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 37) (start := 10) (ms := [2, 2, 3, 3, 4, 2, 3, 2, 8, 7, 4, 3, 6, 4, 3, 4, 3, 4, 5, 6, 5, 4, 5, 4, 5, 4, 4]) (by omega) (by decide)

private lemma strip_c_sub_b {b c : ℕ} (hb : 10 ≤ b) (h1 : b < c) (h2 : c ≤ b + 8) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : c = b + 1 ∨ c = b + 2 ∨ c = b + 3 ∨ c = b + 4 ∨ c = b + 5 ∨ c = b + 6 ∨ c = b + 7 ∨ c = b + 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : 5 + 2 ^ b + 2 ^ (b + 1) = polyEval [5, 3] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 2) (t0 := 10) (start := 10) (ms := []) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 2) = polyEval [5, 5] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 2) (t0 := 10) (start := 10) (ms := []) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 3) = polyEval [5, 9] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 11) (start := 10) (ms := [4]) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 4) = polyEval [5, 17] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 21) (start := 10) (ms := [6, 4, 3, 4, 4, 6, 4, 6, 6, 5, 5]) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 5) = polyEval [5, 33] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 14) (start := 10) (ms := [4, 4, 3, 5]) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 6) = polyEval [5, 65] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 23) (start := 10) (ms := [3, 3, 4, 3, 4, 3, 4, 4, 4, 4, 6, 4, 5]) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 7) = polyEval [5, 129] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 26) (start := 10) (ms := [2, 3, 3, 4, 4, 3, 4, 3, 4, 4, 4, 4, 4, 5, 4, 6]) (by omega) (by decide)
  · have heq : 5 + 2 ^ b + 2 ^ (b + 8) = polyEval [5, 257] (2 ^ b) := by simp [polyEval, pow_add]; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 29) (start := 10) (ms := [3, 2, 3, 3, 5, 4, 9, 3, 4, 3, 4, 4, 4, 4, 4, 4, 8, 4, 8]) (by omega) (by decide)

private lemma strip_3c_4b {b c : ℕ} (hb : 10 ≤ b) (h1 : 4 * b ≤ 3 * c + 4) (h2 : 3 * c ≤ 4 * b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : 3 * c + 4 = 4 * b ∨ 3 * c + 3 = 4 * b ∨ 3 * c + 2 = 4 * b ∨ 3 * c + 1 = 4 * b ∨ 3 * c = 4 * b := by omega
  rcases hcases with hd | hd | hd | hd | hd
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 3 * t + 1 ∧ c = 4 * t + 0 := ⟨(b - 1) / 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (3 * t + 1) + 2 ^ (4 * t + 0) = polyEval [5, 0, 0, 2, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 13) (start := 3) (ms := [2, 3, 4, 3, 5, 6, 8, 7, 5, 6]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 3 * t + 3 ∧ c = 4 * t + 3 := ⟨(b - 3) / 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (3 * t + 3) + 2 ^ (4 * t + 3) = polyEval [5, 0, 0, 8, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 15) (start := 3) (ms := [3, 6, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 3 * t + 2 ∧ c = 4 * t + 2 := ⟨(b - 2) / 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (3 * t + 2) + 2 ^ (4 * t + 2) = polyEval [5, 0, 0, 4, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 7) (t0 := 23) (start := 3) (ms := [3, 4, 3, 6, 5, 8, 5, 11, 5, 7, 6, 6, 7, 8, 8, 7, 7, 7, 7, 7]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 3 * t + 1 ∧ c = 4 * t + 1 := ⟨(b - 1) / 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (3 * t + 1) + 2 ^ (4 * t + 1) = polyEval [5, 0, 0, 2, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 11) (start := 3) (ms := [4, 4, 3, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 3 * t + 0 ∧ c = 4 * t + 0 := ⟨(b - 0) / 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (3 * t + 0) + 2 ^ (4 * t + 0) = polyEval [5, 0, 0, 1, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 9) (start := 4) (ms := [3, 3, 4, 4, 4]) (by omega) (by decide)

private lemma strip_2c_3b {b c : ℕ} (hb : 10 ≤ b) (h1 : 3 * b ≤ 2 * c + 7) (h2 : 2 * c ≤ 3 * b + 4) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : 2 * c + 7 = 3 * b ∨ 2 * c + 6 = 3 * b ∨ 2 * c + 5 = 3 * b ∨ 2 * c + 4 = 3 * b ∨ 2 * c + 3 = 3 * b ∨ 2 * c + 2 = 3 * b ∨ 2 * c + 1 = 3 * b ∨ 2 * c = 3 * b ∨ 2 * c = 3 * b + 1 ∨ 2 * c = 3 * b + 2 ∨ 2 * c = 3 * b + 3 ∨ 2 * c = 3 * b + 4 := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 3 ∧ c = 3 * t + 1 := ⟨(b - 3) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 3) + 2 ^ (3 * t + 1) = polyEval [5, 0, 8, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 4) (ms := [2, 3, 6, 3, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 2 ∧ c = 3 * t + 0 := ⟨(b - 2) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 2) + 2 ^ (3 * t + 0) = polyEval [5, 0, 4, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 12) (start := 4) (ms := [2, 3, 4, 3, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 3 ∧ c = 3 * t + 2 := ⟨(b - 3) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 3) + 2 ^ (3 * t + 2) = polyEval [5, 0, 8, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 4) (ms := [3, 4, 3, 4, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 2 ∧ c = 3 * t + 1 := ⟨(b - 2) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 2) + 2 ^ (3 * t + 1) = polyEval [5, 0, 4, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 12) (start := 4) (ms := [4, 3, 3, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 1 ∧ c = 3 * t + 0 := ⟨(b - 1) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 1) + 2 ^ (3 * t + 0) = polyEval [5, 0, 2, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 8) (start := 5) (ms := [4, 5, 3]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 2 ∧ c = 3 * t + 2 := ⟨(b - 2) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 2) + 2 ^ (3 * t + 2) = polyEval [5, 0, 4, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 13) (start := 4) (ms := [6, 3, 4, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 1 ∧ c = 3 * t + 1 := ⟨(b - 1) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 1) + 2 ^ (3 * t + 1) = polyEval [5, 0, 2, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 8) (start := 5) (ms := [4, 3, 3]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 0 ∧ c = 3 * t + 0 := ⟨(b - 0) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 0) + 2 ^ (3 * t + 0) = polyEval [5, 0, 1, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 15) (start := 5) (ms := [4, 4, 4, 9, 7, 6, 5, 6, 6, 7]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 1 ∧ c = 3 * t + 2 := ⟨(b - 1) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 1) + 2 ^ (3 * t + 2) = polyEval [5, 0, 2, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 12) (start := 5) (ms := [3, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 0 ∧ c = 3 * t + 1 := ⟨(b - 0) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 0) + 2 ^ (3 * t + 1) = polyEval [5, 0, 1, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 8) (t0 := 22) (start := 5) (ms := [3, 3, 5, 5, 5, 5, 5, 7, 6, 8, 6, 8, 7, 7, 8, 8, 8]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 1 ∧ c = 3 * t + 3 := ⟨(b - 1) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 1) + 2 ^ (3 * t + 3) = polyEval [5, 0, 2, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 5) (ms := [3, 3, 6, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = 2 * t + 0 ∧ c = 3 * t + 2 := ⟨(b - 0) / 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (2 * t + 0) + 2 ^ (3 * t + 2) = polyEval [5, 0, 1, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 12) (start := 5) (ms := [2, 3, 3, 5, 4, 4, 4]) (by omega) (by decide)

private lemma strip_c_2b {b c : ℕ} (hb : 10 ≤ b) (h1 : 2 * b ≤ c + 8) (h2 : c ≤ 2 * b + 7) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : c + 8 = 2 * b ∨ c + 7 = 2 * b ∨ c + 6 = 2 * b ∨ c + 5 = 2 * b ∨ c + 4 = 2 * b ∨ c + 3 = 2 * b ∨ c + 2 = 2 * b ∨ c + 1 = 2 * b ∨ c = 2 * b ∨ c = 2 * b + 1 ∨ c = 2 * b + 2 ∨ c = 2 * b + 3 ∨ c = 2 * b + 4 ∨ c = 2 * b + 5 ∨ c = 2 * b + 6 ∨ c = 2 * b + 7 := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 4 ∧ c = 2 * t + 0 := ⟨b - 4, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 4) + 2 ^ (2 * t + 0) = polyEval [5, 16, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 17) (start := 6) (ms := [2, 3, 3, 5, 4, 3, 9, 4, 5, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 4 ∧ c = 2 * t + 1 := ⟨b - 4, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 4) + 2 ^ (2 * t + 1) = polyEval [5, 16, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 17) (start := 6) (ms := [4, 4, 3, 3, 4, 4, 5, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 3 ∧ c = 2 * t + 0 := ⟨b - 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 3) + 2 ^ (2 * t + 0) = polyEval [5, 8, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 18) (start := 7) (ms := [6, 4, 4, 4, 5, 6, 5, 7, 7, 7, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 3 ∧ c = 2 * t + 1 := ⟨b - 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 3) + 2 ^ (2 * t + 1) = polyEval [5, 8, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 11) (start := 7) (ms := [4, 3, 3, 3]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 2 * t + 0 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (2 * t + 0) = polyEval [5, 4, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 9) (start := 8) (ms := [3]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 2 * t + 1 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (2 * t + 1) = polyEval [5, 4, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 2) (t0 := 8) (start := 8) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 2 * t + 0 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (2 * t + 0) = polyEval [5, 2, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 9) (start := 9) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 2 * t + 1 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (2 * t + 1) = polyEval [5, 2, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 2) (t0 := 9) (start := 9) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 0 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 0) = polyEval [5, 1, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 15) (start := 10) (ms := [9, 9, 7, 7, 7]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 1 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 1) = polyEval [5, 1, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 11) (start := 10) (ms := [4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 2 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 2) = polyEval [5, 1, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 18) (start := 10) (ms := [4, 6, 7, 5, 5, 6, 9, 6]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 3 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 3) = polyEval [5, 1, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 21) (start := 10) (ms := [4, 4, 6, 5, 6, 6, 5, 6, 11, 6, 6]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 4 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 4) = polyEval [5, 1, 16] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 17) (start := 10) (ms := [3, 4, 5, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 5 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 5) = polyEval [5, 1, 32] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 25) (start := 10) (ms := [4, 3, 6, 4, 6, 5, 7, 6, 5, 5, 6, 5, 5, 5, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 6 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 6) = polyEval [5, 1, 64] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 23) (start := 10) (ms := [6, 6, 3, 4, 6, 4, 4, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 2 * t + 7 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (2 * t + 7) = polyEval [5, 1, 128] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 26) (start := 10) (ms := [3, 6, 5, 3, 4, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) (by omega) (by decide)

private lemma strip_c_3b {b c : ℕ} (hb : 10 ≤ b) (h1 : 3 * b ≤ c + 8) (h2 : c ≤ 3 * b + 4) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : c + 8 = 3 * b ∨ c + 7 = 3 * b ∨ c + 6 = 3 * b ∨ c + 5 = 3 * b ∨ c + 4 = 3 * b ∨ c + 3 = 3 * b ∨ c + 2 = 3 * b ∨ c + 1 = 3 * b ∨ c = 3 * b ∨ c = 3 * b + 1 ∨ c = 3 * b + 2 ∨ c = 3 * b + 3 ∨ c = 3 * b + 4 := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 3 ∧ c = 3 * t + 1 := ⟨b - 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 3) + 2 ^ (3 * t + 1) = polyEval [5, 8, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 8) (t0 := 29) (start := 7) (ms := [4, 4, 5, 4, 6, 5, 9, 6, 5, 6, 7, 6, 7, 9, 9, 7, 10, 8, 8, 8, 8, 8]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 3 ∧ c = 3 * t + 2 := ⟨b - 3, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 3) + 2 ^ (3 * t + 2) = polyEval [5, 8, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 7) (ms := [4, 4, 6, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 3 * t + 0 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (3 * t + 0) = polyEval [5, 4, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 9) (start := 8) (ms := [3]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 3 * t + 1 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (3 * t + 1) = polyEval [5, 4, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 19) (start := 8) (ms := [4, 6, 5, 6, 6, 5, 9, 8, 13, 6, 6]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 3 * t + 2 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (3 * t + 2) = polyEval [5, 4, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 6) (t0 := 20) (start := 8) (ms := [6, 6, 6, 7, 5, 6, 7, 6, 6, 6, 6, 6]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 3 * t + 0 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (3 * t + 0) = polyEval [5, 2, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 9) (start := 9) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 3 * t + 1 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (3 * t + 1) = polyEval [5, 2, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 11) (start := 9) (ms := [4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 3 * t + 2 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (3 * t + 2) = polyEval [5, 2, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 3) (t0 := 9) (start := 9) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 3 * t + 0 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (3 * t + 0) = polyEval [5, 1, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 7) (t0 := 18) (start := 10) (ms := [7, 6, 9, 6, 8, 7, 11, 11]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 3 * t + 1 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (3 * t + 1) = polyEval [5, 1, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 10) (start := 10) (ms := []) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 3 * t + 2 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (3 * t + 2) = polyEval [5, 1, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 15) (start := 10) (ms := [4, 6, 6, 5, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 3 * t + 3 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (3 * t + 3) = polyEval [5, 1, 0, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 10) (ms := [4, 5, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 3 * t + 4 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (3 * t + 4) = polyEval [5, 1, 0, 16] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 17) (start := 10) (ms := [7, 4, 5, 4, 4, 4, 4]) (by omega) (by decide)

private lemma strip_c_4b {b c : ℕ} (hb : 10 ≤ b) (h1 : 4 * b ≤ c + 8) (h2 : c ≤ 4 * b) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((5 + 2 ^ b + 2 ^ c) ^ m)).sum := by
  have hcases : c + 8 = 4 * b ∨ c + 7 = 4 * b ∨ c + 6 = 4 * b ∨ c + 5 = 4 * b ∨ c + 4 = 4 * b ∨ c + 3 = 4 * b ∨ c + 2 = 4 * b ∨ c + 1 = 4 * b ∨ c = 4 * b := by omega
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 4 * t + 0 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (4 * t + 0) = polyEval [5, 4, 0, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 15) (start := 8) (ms := [4, 5, 5, 5, 6, 6, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 4 * t + 1 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (4 * t + 1) = polyEval [5, 4, 0, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 12) (start := 8) (ms := [4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 4 * t + 2 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (4 * t + 2) = polyEval [5, 4, 0, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 16) (start := 8) (ms := [7, 7, 7, 9, 5, 5, 5, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 2 ∧ c = 4 * t + 3 := ⟨b - 2, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 2) + 2 ^ (4 * t + 3) = polyEval [5, 4, 0, 0, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 8) (ms := [4, 4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 4 * t + 0 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (4 * t + 0) = polyEval [5, 2, 0, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 13) (start := 9) (ms := [5, 5, 5, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 4 * t + 1 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (4 * t + 1) = polyEval [5, 2, 0, 0, 2] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 11) (start := 9) (ms := [4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 4 * t + 2 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (4 * t + 2) = polyEval [5, 2, 0, 0, 4] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 5) (t0 := 15) (start := 9) (ms := [6, 6, 5, 5, 5, 5]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 1 ∧ c = 4 * t + 3 := ⟨b - 1, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 1) + 2 ^ (4 * t + 3) = polyEval [5, 2, 0, 0, 8] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 14) (start := 9) (ms := [4, 4, 4, 4, 4]) (by omega) (by decide)
  · obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, b = t + 0 ∧ c = 4 * t + 0 := ⟨b - 0, by omega, by omega⟩
    rw [ht2, ht1]
    have heq : 5 + 2 ^ (t + 0) + 2 ^ (4 * t + 0) = polyEval [5, 1, 0, 0, 1] (2 ^ t) := by simp only [polyEval, List.foldr_cons, List.foldr_nil, pow_add, pow_mul']; ring
    rw [heq]; exact odd_of_checkRayFull (fuel := 80) (m := 4) (t0 := 10) (start := 10) (ms := []) (by omega) (by decide)

lemma all_mod8_eq5 {y : ℕ} (hmod : y % 8 = 5) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
  obtain ⟨b, c, hb3, hbc, rfl⟩ := decomp_mod8_eq5 hmod hsum
  by_cases hb10 : b ≤ 9
  · exact strip_small_b hb3 hb10 hbc
  · have hb : 10 ≤ b := by omega
    by_cases hsb : c ≤ b + 8
    · exact strip_c_sub_b hb hbc hsb
    · by_cases hc4 : 4 * b + 1 ≤ c
      · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = u + 10 ∧ c = 4 * u + v + 41 :=
          ⟨b - 10, c - (4 * b + 1), by omega, by omega⟩
        exact chamber_C1 u v
      · by_cases hs4 : 4 * b ≤ c + 8
        · exact strip_c_4b hb hs4 (by omega)
        · by_cases hc3 : 3 * b + 5 ≤ c
          · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = u + v + 14 ∧ c = 4 * u + 3 * v + 47 :=
              ⟨c - (3 * b + 5), (4 * b - 9) - c, by omega, by omega⟩
            exact chamber_C2 u v
          · by_cases hs3 : 3 * b ≤ c + 8
            · exact strip_c_3b hb hs3 (by omega)
            · by_cases hc2 : 2 * b + 8 ≤ c
              · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = u + v + 17 ∧ c = 3 * u + 2 * v + 42 :=
                  ⟨c - (2 * b + 8), (3 * b - 9) - c, by omega, by omega⟩
                exact chamber_C3 u v
              · by_cases hs2 : 2 * b ≤ c + 8
                · exact strip_c_2b hb hs2 (by omega)
                · by_cases hc32 : 3 * b + 5 ≤ 2 * c
                  · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = u + 2 * v + 23 ∧ c = 2 * u + 3 * v + 37 :=
                      ⟨2 * c - (3 * b + 5), (2 * b - 9) - c, by omega, by omega⟩
                    exact chamber_C4 u v
                  · by_cases hs32 : 3 * b ≤ 2 * c + 7
                    · exact strip_2c_3b hb hs32 (by omega)
                    · by_cases hc43 : 4 * b + 1 ≤ 3 * c
                      · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = 2 * u + 3 * v + 26 ∧ c = 3 * u + 4 * v + 35 :=
                          ⟨3 * c - (4 * b + 1), (3 * b - 8) - 2 * c, by omega, by omega⟩
                        exact chamber_C5 u v
                      · by_cases hs43 : 4 * b ≤ 3 * c + 4
                        · exact strip_3c_4b hb hs43 (by omega)
                        · obtain ⟨u, v, rfl, rfl⟩ : ∃ u v : ℕ, b = 3 * u + v + 32 ∧ c = 4 * u + v + 41 :=
                            ⟨c - (b + 9), (4 * b - 5) - 3 * c, by omega, by omega⟩
                          exact chamber_C6 u v

end W4_5


/-- Complete unconditional theorem for ALL odd weight-4 bases with `y % 8 ≠ 1`
(covering 75% of all odd weight-4 bases, including `y = 15`). -/
theorem weight_four_not_one_mod_eight {y : ℕ}
    (hodd : Odd y) (hmod : y % 8 ≠ 1) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum := by
  have hcases : y % 8 = 5 ∨ y % 4 = 3 := by
    rcases hodd with ⟨t, rfl⟩
    omega
  rcases hcases with hm5 | hm3
  · exact W4_5.all_mod8_eq5 hm5 hsum
  · by_cases h15 : y = 15
    · subst h15
      exact ⟨4, by norm_num, odd_of_checkOdd (fuel := 10) (by decide)⟩
    · exact W4_3.all_mod4_eq3 hm3 hsum h15

/-- Corollary for arbitrary positive weight-4 integers `x = 2^r * y` whose odd part satisfies `y % 8 ≠ 1`. -/
theorem weight_four_even_shift {x : ℕ} (hx : 0 < x)
    (hsum : (Nat.digits 2 x).sum = 4)
    (hmod : ∀ r y : ℕ, Odd y → x = 2 ^ r * y → y % 8 ≠ 1) :
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (x ^ m)).sum := by
  obtain ⟨r, y, hy_odd, rfl⟩ := exists_odd_mul_two_pow x hx
  have hy_pos : 0 < y := by
    rcases hy_odd with ⟨t, rfl⟩
    omega
  have hysum : (Nat.digits 2 y).sum = 4 := by
    rwa [digits_two_pow_mul hy_pos] at hsum
  obtain ⟨m, hm, hod⟩ := weight_four_not_one_mod_eight hy_odd (hmod r y hy_odd rfl) hysum
  refine ⟨m, hm, ?_⟩
  rw [mul_pow, ← pow_mul, digits_two_pow_mul (pow_pos hy_pos m)]
  exact hod

end Weight4Odious
