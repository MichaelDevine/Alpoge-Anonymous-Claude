module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial AbcStatement

def IsCoprimeAbsNeZeroPred (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPrimeDvdPred22 (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def linearRecurrenceDef_48 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma abs_le_lem_1862 {x y : ℤ} (hx : IsPrimeDvdPred22 x) (hy : IsPrimeDvdPred22 y) : IsPrimeDvdPred22 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma exp_le_lem_430 (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma abelian_heights_le_lem_140 {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma coprime_abs_le_lem_2 (m n : ℕ) : naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n := by
  have hm1 := exp_le_lem_430 m
  have hn1 := exp_le_lem_430 n
  have h0 : naturalRadical 0 = 1 := by simp [naturalRadical]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma core_arithmetic_le_of_prime_lem_98 {x : ℤ} (hx0 : x ≠ 0) (hx : IsPrimeDvdPred22 x) : naturalRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma linear_recurrence_eq_of_nat_deg_lem_4 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (coeffNatDegSumDef_18 f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, coeffNatDegSumDef_18]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def natDegProdDef : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma separable_nat_deg_eq_lem_2 : natDegProdDef.natDegree = 5 := by
  rw [natDegProdDef, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma separable_prod_mem_lem_2 : (natDegProdDef.map (Int.castRingHom ℚ)).Separable := by
  have h : natDegProdDef.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [natDegProdDef, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma linear_recurrence_eq_lem_658 (x : ℚ) :
    (natDegProdDef.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [natDegProdDef, Finset.prod_range_succ]

private lemma linear_recurrence_eq_lem_140 (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    coeffNatDegSumDef_18 natDegProdDef a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := linear_recurrence_eq_of_nat_deg_lem_4 natDegProdDef a hr
  rw [separable_nat_deg_eq_lem_2, linear_recurrence_eq_lem_658] at h
  have h' : (coeffNatDegSumDef_18 natDegProdDef a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma linear_recurrence_eq_lem_774 : natDegProdDef =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [natDegProdDef, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma coprime_coeff_nat_deg_ne_zero_lem (i : ℕ) : |natDegProdDef.coeff i| ≤ (50 : ℕ) := by
  rw [linear_recurrence_eq_lem_774]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma coeff_abs_le_of_nat_deg_lem {K : ℝ}
    (h_le_hyp_3118 : ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 natDegProdDef a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((natDegProdDef.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (naturalRadical (b * coeffNatDegSumDef_18 natDegProdDef a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (matrix_linear_eq_lem_10524 : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPrimeDvdPred22 (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ IsPrimeDvdPred22 a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ IsPrimeDvdPred22 (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ IsPrimeDvdPred22 (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, core_arithmetic_ne_zero_lem_70⟩ : a + 3 * r ≠ 0 ∧ IsPrimeDvdPred22 (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, matrix_linear_le_lem_512⟩ : a + 4 * r ≠ 0 ∧ IsPrimeDvdPred22 (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have prop_fld_1538 : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : IsPrimeDvdPred22 M :=
    abs_le_lem_1862 (abs_le_lem_1862 (abs_le_lem_1862 (abs_le_lem_1862 p0 p1) p2) core_arithmetic_ne_zero_lem_70) matrix_linear_le_lem_512
  have coeff_ne_zero_of_val_lem : r * coeffNatDegSumDef_18 natDegProdDef a r ≠ 0 := by
    rw [linear_recurrence_eq_lem_140 a hr]
    exact mul_ne_zero hr prop_fld_1538
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_le_hyp_3118 a r matrix_linear_eq_lem_10524 coeff_ne_zero_of_val_lem
  rw [linear_recurrence_eq_lem_140 a hr, separable_nat_deg_eq_lem_2] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_24460 : naturalRadical (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc naturalRadical (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * naturalRadical M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((coprime_abs_le_lem_2 _ _).trans
            (Nat.mul_le_mul_right _ (abelian_heights_le_lem_140 (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * naturalRadical M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (core_arithmetic_le_of_prime_lem_98 prop_fld_1538 hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (naturalRadical (r * M).natAbs : ℝ) with h_eq_hyp_7114
  have h_abs_hyp_174 : |(r : ℝ)| ≤ H := le_max_right _ _
  have h_mem_hyp_4096 : |(a : ℝ)| ≤ H := le_max_left _ _
  have h_le_hyp_1782 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have h_ne_zero_hyp_280 : 0 < H := by linarith
  have h_abs_hyp_36 : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k core_arithmetic_exists_lem_758 h_le_hyp_14932
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg core_arithmetic_exists_lem_758]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have h_step_hyp_41126 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact h_abs_hyp_36 _ (by norm_num) (by norm_num)
  have h_le_hyp_668 : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [h_eq_hyp_7114]; exact_mod_cast h_step_hyp_24460
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have matrix_linear_eq_lem_5150 : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [matrix_linear_eq_lem_5150] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_ne_zero_hyp_280.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add h_ne_zero_hyp_280]
    norm_num
  have h_step_hyp_14068 : 0 ≤ R := Nat.cast_nonneg _
  have h_lt_hyp_1750 : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE polynomial_rings_le_of_mvpoly_poly_lem_152 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left h_le_hyp_668 (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left h_lt_hyp_1750 (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt h_ne_zero_hyp_280.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem linear_recurrence_prop_lem_48 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred10 K) :
    IsCoprimeAbsNeZeroPred (linearRecurrenceDef_48 K) := by
  intro a r hr matrix_linear_eq_lem_10524 hk
  have hB := coeff_abs_le_of_nat_deg_lem (K := (K natDegProdDef.natDegree 50 3 : ℝ))
    (fun a b hab coeff_ne_zero_of_val_lem => h natDegProdDef separable_prod_mem_lem_2 50 3 coprime_coeff_nat_deg_ne_zero_lem a b hab coeff_ne_zero_of_val_lem)
    hr matrix_linear_eq_lem_10524 hk
  rw [separable_nat_deg_eq_lem_2] at hB
  have hC : ((linearRecurrenceDef_48 K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [linearRecurrenceDef_48]
    norm_num
  have ha : (|a| : ℝ) ≤ ((linearRecurrenceDef_48 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((linearRecurrenceDef_48 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem linear_recurrence_eq_lem_536 {B : ℕ} (h : IsCoprimeAbsNeZeroPred B) : IsCoprimeAbsNeZeroPred10 := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, matrix_linear_eq_lem_10524, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr matrix_linear_eq_lem_10524 hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end Corollaries
