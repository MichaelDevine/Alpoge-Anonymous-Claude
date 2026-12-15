module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

public section

namespace Corollaries

open AbcStatement Real

private theorem core_arithmetic_mem_lem_102 (m p : ℕ) :
    (naturalRadical m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  unfold naturalRadical
  rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]]
  exact Finset.sum_ite_eq' _ _ _

private theorem core_arithmetic_ne_zero_lem_234 (m : ℕ) : naturalRadical m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero

private theorem core_arithmetic_ne_zero_lem_380 (x k : ℤ) : prodDef_90 x k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).pos
    split_ifs <;> positivity

private theorem core_arithmetic_mem_of_prime_lem_8 (x k : ℤ) {p : ℕ} (hp : p.Prime) :
    (prodDef_90 x k).factorization p =
      if p ∈ k.natAbs.primeFactors then (if (p : ℤ) ∣ x then 2 else 1) else 0 := by
  unfold prodDef_90
  rw [Nat.factorization_prod fun q hq => by
      have := (Nat.prime_of_mem_primeFactors hq).pos
      split_ifs <;> positivity,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    have hq' := Nat.prime_of_mem_primeFactors hq
    change _ = if q = p then (if (q : ℤ) ∣ x then 2 else 1) else 0
    by_cases h2 : q = p
    · subst h2
      by_cases h1 : (q : ℤ) ∣ x <;> simp [h1, Nat.factorization_pow, hq'.factorization]
    · by_cases h1 : (q : ℤ) ∣ x <;>
        simp [h1, h2, Nat.factorization_pow, hq'.factorization]]
  exact Finset.sum_ite_eq' _ _ _

private theorem core_arithmetic_iff_of_prime_lem_6 {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∈ k.natAbs.primeFactors ↔ (p : ℤ) ∣ k := by
  rw [Nat.mem_primeFactors, Int.ofNat_dvd_left]
  exact ⟨fun h => h.2.1, fun h => ⟨hp, h, Int.natAbs_ne_zero.mpr hk⟩⟩

private theorem core_arithmetic_dvd_of_prime_lem_24 (x : ℤ) {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpk : (p : ℤ) ∣ k) : (prodDef_90 x k).factorization p = if (p : ℤ) ∣ x then 2 else 1 := by
  rw [core_arithmetic_mem_of_prime_lem_8 x k hp]
  simp [(core_arithmetic_iff_of_prime_lem_6 hk hp).2 hpk]

private theorem core_arithmetic_iff_of_prime_lem {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime)
    (n : ℕ) : (p : ℤ) ^ n ∣ x ↔ n ≤ x.natAbs.factorization p := by
  rw [← Nat.cast_pow, Int.ofNat_dvd_left]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)

private theorem core_arithmetic_iff_of_prime_lem_2 {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ x ↔ 1 ≤ x.natAbs.factorization p := by
  simpa using core_arithmetic_iff_of_prime_lem hx hp 1

private theorem core_arithmetic_dvd_lem_38 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hk : x ^ 3 - y ^ 2 ≠ 0)
    (h_step_hyp_26672 : IsPrimeDvdPred4 x y) {Q : ℤ} (hQ : Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2)) :
    Int.gcd (x ^ 3) (-y ^ 2) * naturalRadical Q.natAbs ∣ x.natAbs * y.natAbs * prodDef_90 x (x ^ 3 - y ^ 2) := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hG : Int.gcd (x ^ 3) (-y ^ 2) = Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) := by
    simp [Int.gcd, Int.natAbs_pow]
  rw [hG]
  have hC := core_arithmetic_ne_zero_lem_380 x (x ^ 3 - y ^ 2)
  have hR := core_arithmetic_ne_zero_lem_234 Q.natAbs
  have hg : Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) ≠ 0 := Nat.gcd_ne_zero_left (pow_ne_zero 3 hX)
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hg hR)
    (mul_ne_zero (mul_ne_zero hX hY) hC)).mp fun p hp => ?_
  rw [Nat.factorization_mul hg hR, Nat.factorization_mul (mul_ne_zero hX hY) hC,
    Nat.factorization_mul hX hY,
    Nat.factorization_gcd (pow_ne_zero 3 hX) (pow_ne_zero 2 hY)]
  simp only [Finsupp.add_apply, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, core_arithmetic_mem_lem_102]
  have hxa := core_arithmetic_iff_of_prime_lem_2 hx hp
  have hyb := core_arithmetic_iff_of_prime_lem_2 hy hp
  have hab : ¬ (4 ≤ x.natAbs.factorization p ∧ 6 ≤ y.natAbs.factorization p) := fun h =>
    h_step_hyp_26672 p hp ⟨(core_arithmetic_iff_of_prime_lem hx hp 4).2 h.1,
      (core_arithmetic_iff_of_prime_lem hy hp 6).2 h.2⟩
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases hpk : (p : ℤ) ∣ x ^ 3 - y ^ 2
  · have hc := core_arithmetic_dvd_of_prime_lem_24 x hk hp hpk
    have h1 : 1 ≤ (prodDef_90 x (x ^ 3 - y ^ 2)).factorization p := by rw [hc]; split_ifs <;> omega
    have h2 : 1 ≤ x.natAbs.factorization p → (prodDef_90 x (x ^ 3 - y ^ 2)).factorization p = 2 :=
      fun h => by rw [hc]; simp [hxa.2 h]
    by_cases hm : p ∈ Q.natAbs.primeFactors <;> simp only [hm, ite_true, ite_false] <;> omega
  · have hnab : ¬ (1 ≤ x.natAbs.factorization p ∧ 1 ≤ y.natAbs.factorization p) := fun h =>
      hpk (dvd_sub (dvd_pow (hxa.2 h.1) (by norm_num)) (dvd_pow (hyb.2 h.2) (by norm_num)))
    have hm' : p ∈ Q.natAbs.primeFactors →
        1 ≤ x.natAbs.factorization p ∨ 1 ≤ y.natAbs.factorization p := fun h => by
      have hpQ : (p : ℤ) ∣ Q := Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors h)
      rcases hpr.dvd_or_dvd (hpQ.trans hQ) with h' | h'
      · rcases hpr.dvd_or_dvd h' with h'' | h''
        · exact Or.inl (hxa.1 (hpr.dvd_of_dvd_pow h''))
        · exact Or.inr (hyb.1 (hpr.dvd_of_dvd_pow h''))
      · exact absurd h' hpk
    by_cases hm : p ∈ Q.natAbs.primeFactors
    · have := hm' hm
      simp only [hm, ite_true]
      omega
    · simp only [hm, ite_false]
      omega

private theorem core_arithmetic_dvd_lem_76 {y : ℤ} (hy : y ≠ 0) (h_step_hyp_26672 : IsPrimeDvdPred4 0 y) :
    y.natAbs ^ 2 ∣ prodDef_90 0 (0 ^ 3 - y ^ 2) ^ 5 := by
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hk : (0 : ℤ) ^ 3 - y ^ 2 ≠ 0 := by simpa using hy
  have hC := core_arithmetic_ne_zero_lem_380 0 ((0 : ℤ) ^ 3 - y ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hY) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hb : y.natAbs.factorization p ≤ 5 := by
    by_contra h
    exact h_step_hyp_26672 p hp ⟨dvd_zero _, (core_arithmetic_iff_of_prime_lem hy hp 6).2 (by omega)⟩
  by_cases hpy : (p : ℤ) ∣ y
  · have hpk : (p : ℤ) ∣ (0 : ℤ) ^ 3 - y ^ 2 := dvd_sub (dvd_zero _) (dvd_pow hpy (by norm_num))
    rw [core_arithmetic_dvd_of_prime_lem_24 0 hk hp hpk]
    simp only [dvd_zero, ite_true]
    omega
  · have := (core_arithmetic_iff_of_prime_lem_2 hy hp).not.mp hpy
    omega

private theorem core_arithmetic_dvd_lem_72 {x : ℤ} (hx : x ≠ 0) (h_step_hyp_26672 : IsPrimeDvdPred4 x 0) :
    x.natAbs ^ 3 ∣ prodDef_90 x (x ^ 3 - 0 ^ 2) ^ 5 := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hk : x ^ 3 - (0 : ℤ) ^ 2 ≠ 0 := by simpa using hx
  have hC := core_arithmetic_ne_zero_lem_380 x (x ^ 3 - (0 : ℤ) ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hX) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have ha : x.natAbs.factorization p ≤ 3 := by
    by_contra h
    exact h_step_hyp_26672 p hp ⟨(core_arithmetic_iff_of_prime_lem hx hp 4).2 (by omega), dvd_zero _⟩
  by_cases hpx : (p : ℤ) ∣ x
  · have hpk : (p : ℤ) ∣ x ^ 3 - (0 : ℤ) ^ 2 := dvd_sub (dvd_pow hpx (by norm_num)) (dvd_zero _)
    rw [core_arithmetic_dvd_of_prime_lem_24 x hk hp hpk]
    simp only [hpx, ite_true]
    omega
  · have := (core_arithmetic_iff_of_prime_lem_2 hx hp).not.mp hpx
    omega

private theorem core_arithmetic_le_lem_2764 {M Q K ε : ℝ} (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hε : 0 < ε) (h_le_hyp_15370 : ε < 1 / 5) (h : M ≤ Q ^ 5) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  calc M ^ ((1 - 5 * ε) / 6) ≤ (Q ^ (5 : ℝ)) ^ ((1 - 5 * ε) / 6) := by
        refine Real.rpow_le_rpow hM ?_ he
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h
    _ = Q ^ (5 * ((1 - 5 * ε) / 6)) := by rw [← Real.rpow_mul (by linarith)]
    _ ≤ Q ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    _ ≤ K * Q ^ (1 + ε) := le_mul_of_one_le_left (by positivity) hK

private theorem core_arithmetic_le_lem_2646 {M P Q K ε : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 < ε) (h_eq_hyp_5400 : P ^ 6 ≤ M ^ 5) (h : M ≤ K * (P * Q) ^ (1 + ε)) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have hP' : P ≤ M ^ ((5 : ℝ) / 6) := by
    have h1 : P = (P ^ 6) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]; norm_num
    have h2 : M ^ ((5 : ℝ) / 6) = (M ^ 5) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) h_eq_hyp_5400 (by norm_num)
  have hsplit : M = M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) := by
    rw [← Real.rpow_add hM, show (1 - 5 * ε) / 6 + 5 * (1 + ε) / 6 = 1 by ring, Real.rpow_one]
  have deriv_coeff_nat_deg_le_lem_6 : P ^ (1 + ε) ≤ M ^ (5 * (1 + ε) / 6) :=
    calc P ^ (1 + ε) ≤ (M ^ ((5 : ℝ) / 6)) ^ (1 + ε) := Real.rpow_le_rpow hP hP' (by linarith)
      _ = M ^ (5 * (1 + ε) / 6) := by rw [← Real.rpow_mul hM.le]; ring_nf
  have hB : 0 < M ^ (5 * (1 + ε) / 6) := Real.rpow_pos_of_pos hM _
  refine le_of_mul_le_mul_right ?_ hB
  calc M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) = M := hsplit.symm
    _ ≤ K * (P * Q) ^ (1 + ε) := h
    _ = K * (P ^ (1 + ε) * Q ^ (1 + ε)) := by rw [Real.mul_rpow hP hQ]
    _ ≤ K * (M ^ (5 * (1 + ε) / 6) * Q ^ (1 + ε)) := by gcongr
    _ = K * Q ^ (1 + ε) * M ^ (5 * (1 + ε) / 6) := by ring

theorem core_arithmetic_ne_zero_lem_244 : IsAbelianHeightsLePred30 := by
  intro ε K hε h_le_hyp_15370 hK habc x y coeff_ne_zero_of_val_lem h_step_hyp_26672
  have hk : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have val_fld_5594 := core_arithmetic_ne_zero_lem_380 x (x ^ 3 - y ^ 2)
  have h_step_hyp_9322 : (1 : ℝ) ≤ prodDef_90 x (x ^ 3 - y ^ 2) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr val_fld_5594
  have prop_fld_1538 : (0 : ℤ) < max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| :=
    lt_of_lt_of_le (abs_pos.mpr hk) (le_max_right _ _)
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by rintro rfl; exact coeff_ne_zero_of_val_lem rfl
    refine core_arithmetic_le_lem_2764 (by exact_mod_cast prop_fld_1538.le) h_step_hyp_9322 hK hε h_le_hyp_15370 ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero val_fld_5594) 5) (core_arithmetic_dvd_lem_76 hy h_step_hyp_26672)
    have h_step_hyp_49394 : max (max (|(0 : ℤ)| ^ 3) (y ^ 2)) |(0 : ℤ) ^ 3 - y ^ 2| =
        ((y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow, sq_abs, sq_nonneg]
    rw [h_step_hyp_49394]
    exact_mod_cast hd
  by_cases hy : y = 0
  · subst hy
    refine core_arithmetic_le_lem_2764 (by exact_mod_cast prop_fld_1538.le) h_step_hyp_9322 hK hε h_le_hyp_15370 ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero val_fld_5594) 5) (core_arithmetic_dvd_lem_72 hx h_step_hyp_26672)
    have h_step_hyp_49394 : max (max (|x| ^ 3) ((0 : ℤ) ^ 2)) |x ^ 3 - (0 : ℤ) ^ 2| =
        ((x.natAbs ^ 3 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow]
    rw [h_step_hyp_49394]
    exact_mod_cast hd
  have h_eq_hyp_1510 := habc (x ^ 3) (-y ^ 2) (x ^ 3 - y ^ 2) (pow_ne_zero 3 hx)
    (neg_ne_zero.mpr (pow_ne_zero 2 hy)) hk (by ring)
  have hgx : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ x ^ 3 := Int.gcd_dvd_left ..
  have hgy : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ -y ^ 2 := Int.gcd_dvd_right ..
  have hg1 : 1 ≤ Int.gcd (x ^ 3) (-y ^ 2) := Int.gcd_pos_of_ne_zero_left _ (pow_ne_zero 3 hx)
  have h_eq_hyp_322 : ∀ Q : ℤ, Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) →
      Int.gcd (x ^ 3) (-y ^ 2) * naturalRadical Q.natAbs ∣
        x.natAbs * y.natAbs * prodDef_90 x (x ^ 3 - y ^ 2) :=
    fun Q hQ => core_arithmetic_dvd_lem_38 hx hy hk h_step_hyp_26672 hQ
  generalize Int.gcd (x ^ 3) (-y ^ 2) = g at h_eq_hyp_1510 hgx hgy hg1 h_eq_hyp_322
  have hgk : (g : ℤ) ∣ x ^ 3 - y ^ 2 := by
    have := dvd_add hgx hgy
    rwa [← sub_eq_add_neg] at this
  have hA := Int.ediv_mul_cancel hgx
  have hB := Int.ediv_mul_cancel hgy
  have hC := Int.ediv_mul_cancel hgk
  have h_dvd_hyp_24 : x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) * ((x ^ 3 - y ^ 2) / (g : ℤ)) ∣
      x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) := by
    refine ⟨-((g : ℤ) ^ 3), ?_⟩
    calc x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) =
        -((x ^ 3 / (g : ℤ) * g) * (-y ^ 2 / (g : ℤ) * g) * ((x ^ 3 - y ^ 2) / (g : ℤ) * g)) := by
          rw [hA, hB, hC]; ring
      _ = _ := by ring
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero
    (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)) val_fld_5594)) (h_eq_hyp_322 _ h_dvd_hyp_24)
  simp only [abs_pow, abs_neg, sq_abs] at h_eq_hyp_1510
  have h_le_hyp_8760 : (x.natAbs : ℝ) ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  have h_mem_hyp_2592 : (y.natAbs : ℝ) ^ 2 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (sq_abs y).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h_le_hyp_13140 : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    exact_mod_cast prop_fld_1538
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  refine core_arithmetic_le_lem_2646 (P := (x.natAbs : ℝ) * y.natAbs) h_le_hyp_13140
    (by positivity) (by positivity) (by linarith) hε ?_ ?_
  · calc ((x.natAbs : ℝ) * y.natAbs) ^ 6 = ((x.natAbs : ℝ) ^ 3) ^ 2 * ((y.natAbs : ℝ) ^ 2) ^ 3 := by
          ring
      _ ≤ M ^ 2 * M ^ 3 := by gcongr
      _ = M ^ 5 := by ring
  · have h_step_hyp_16280 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    calc _ ≤ _ := h_eq_hyp_1510
      _ = K * ((g : ℝ) * (naturalRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by ring
      _ ≤ K * ((g : ℝ) ^ (1 + ε) *    (naturalRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by
        gcongr
        exact Real.self_le_rpow_of_one_le h_step_hyp_16280 (by linarith)
      _ = K * ((g : ℝ) * (naturalRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ)) ^ (1 + ε) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ K * ((x.natAbs : ℝ) * y.natAbs * prodDef_90 x (x ^ 3 - y ^ 2)) ^ (1 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
          (by linarith)
        exact_mod_cast hle

end Corollaries
