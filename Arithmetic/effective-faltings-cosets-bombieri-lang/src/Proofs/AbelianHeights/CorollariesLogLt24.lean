module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff

@[expose] public section

namespace Corollaries

open AbcStatement Real WeierstrassCurve

private theorem log_lt_lem_24 (A B : ℤ) : 0 < logAbsDef A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem abelian_heights_eq_lem_2098 {A B : ℤ} {x y : ℚ}
    (h : (abelianHeightsDef_798 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [abelianHeightsDef_798] using h1

private theorem witt_subspace_ne_zero_lem_74 {A B : ℤ} {P : WittSubspaceStruct44 A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem log_abs_ne_zero_lem_2 {A B : ℤ} {Q : WittSubspaceStruct44 A B} (hQ : Q ≠ 0) : IsAbsPropPred14 Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem log_le_lem_92 {A B : ℤ} (Q : WittSubspaceStruct44 A B) :
    Real.log (IsAbsPropPred14 Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [IsAbsPropPred14, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [IsAbsPropPred14, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem abelian_heights_eq_lem_1556 (hQ : IsWittSubspaceNeZeroPred6) {A B : ℤ} (hd : wittSubspaceDef_222 A B ≠ 0)
    (P : WittSubspaceStruct44 A B) (k : ℕ) : logHeightDef_4 (k • P) = (k : ℝ) ^ 2 * logHeightDef_4 P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem log_le_of_log_height_lem {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (naturalRadical x.den) + C₂ * logAbsDef A B)
    {A B : ℤ} (hd : wittSubspaceDef_222 A B ≠ 0) {Q : WittSubspaceStruct44 A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (naturalRadical (IsAbsPropPred14 Q)) + C₂ * logAbsDef A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, abelianHeightsDef_798]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (abelian_heights_eq_lem_2098 h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [IsAbsPropPred14, Matrix.cons_val_zero]
    linarith

private theorem log_sum_le_of_prod_lem_4 {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : naturalRadical D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (naturalRadical D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero mvpoly_poly_tot_deg_le_lem_206) h
  have h_integral_hyp_2 : 0 < naturalRadical D := by
    unfold naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h_eq_hyp_2980 : (0 : ℝ) < naturalRadical D := by exact_mod_cast h_integral_hyp_2
  calc 2 * Real.log (naturalRadical D) = Real.log ((naturalRadical D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos h_eq_hyp_2980 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem log_le_lem_670 {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem abs_le_lem_2214 {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (matrix_eq_zero_lem_168 : 0 < J)
    (hx : 1 ≤ x) (h_step_hyp_17692 : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (core_arithmetic_exists_lem_758 : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc matrix_eq_zero_lem_168).le.trans h_step_hyp_17692
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have h_abs_le_hyp_8 : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) matrix_eq_zero_lem_168.le
  have h_abs_le_hyp_128 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) matrix_eq_zero_lem_168.le
  have h_step_hyp_37480 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) matrix_eq_zero_lem_168.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left h_abs_le_hyp_8 core_arithmetic_exists_lem_758).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) matrix_eq_zero_lem_168.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left h_step_hyp_17692 hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 matrix_eq_zero_lem_168
  have core_arithmetic_eq_lem_23628 : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have h_dvd_hyp_98 : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem abelian_heights_le_lem_606 {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem abs_eq_lem_386 (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(abelianHeightsDef_22 : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [abelianHeightsDef_22, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem abelian_heights_eq_lem_2842 : IsAbelianHeightsEqPred946 := by
  intro D E hH hC₁ hC₂ h_step_hyp_22196 h_step_hyp_5028 h_step_hyp_40504
  obtain ⟨hc, h_step_hyp_29508⟩ := h_step_hyp_40504
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have log_height_le_lem_26 := h_step_hyp_22196 A B hd P hP n hn2 coeff_ne_zero_of_val_lem
  have matrix_eq_zero_lem_168 := log_lt_lem_24 A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact witt_subspace_ne_zero_lem_74 hP (by omega)
  have hL := log_le_of_log_height_lem hC₂ hd h2n
  have h_le_hyp_10888 : (n : ℝ) ^ 2 * logHeightDef_4 P - (abelianHeightsDef_22 : ℝ) * logAbsDef A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [abelian_heights_eq_lem_1556 hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, IsAbsPropPred14 ((n / l) • P) ≠ 0 := fun l hl =>
    log_abs_ne_zero_lem_2 (witt_subspace_ne_zero_lem_74 hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have val_fld_4958 := log_sum_le_of_prod_lem_4 hnz log_height_le_lem_26
  have polynomial_rings_le_lem_644 : ∑ l ∈ n.primeFactors, Real.log (IsAbsPropPred14 ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * logHeightDef_4 P * (1 / (l : ℝ) ^ 2) +
        (abelianHeightsDef_22 : ℝ) * logAbsDef A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have mvpoly_poly_ideal_exists_lem_42 := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [abelian_heights_eq_lem_1556 hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at mvpoly_poly_ideal_exists_lem_42
    have diff_on_diff_exists_lem_8 := log_le_lem_92 ((n / l) • P)
    have h_ne_zero_hyp_608 : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * logHeightDef_4 P =
        (n : ℝ) ^ 2 * logHeightDef_4 P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at polynomial_rings_le_lem_644
  obtain ⟨hS, hcard⟩ := h_step_hyp_5028 n (by omega)
  have h_card_le_hyp_74 : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (log_le_lem_670 (by omega))
  have hbound := abs_le_lem_2214 hc matrix_eq_zero_lem_168 hx1 (h_step_hyp_29508 A B hd hr P hP) hS h_card_le_hyp_74
    (Nat.cast_nonneg _) hL h_le_hyp_10888 (val_fld_4958.trans polynomial_rings_le_lem_644)
  have hle := abelian_heights_le_lem_606 hx1 hbound
  rw [abs_eq_lem_386] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end Corollaries
