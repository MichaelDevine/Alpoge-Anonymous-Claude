module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

structure ConvexMeasureNs326 (S S₁ δ : ℝ) : Prop where
  prop_fld_2148 : 10 ^ 9 ≤ S₁
  prop_fld_560 : S₁ ^ 8 ≤ S
  prop_fld_1112 : 1 / (4 * S₁) ≤ δ
  prop_fld_2226 : δ ≤ 1
  coeff_nat_deg_sum_iff_lem : ∃ ω : ConvexMeasureNs10, S ^ 140 ≤ ω.Λ

namespace ConvexMeasureNs326

variable {S S₁ δ : ℝ}

theorem combinatorics_graph_le_lem_2402 (hr : ConvexMeasureNs326 S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.prop_fld_2148]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.prop_fld_560

theorem core_arithmetic_exists_lem_20 (hr : ConvexMeasureNs326 S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.prop_fld_2148
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.combinatorics_graph_le_lem_2402
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  refine ⟨h1, hS, by linarith, prop_fld_1244, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.prop_fld_1112
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.prop_fld_1112
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem log_le_lem_222 (hr : ConvexMeasureNs326 S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h_dvd_hyp_98 := hr.prop_fld_560
  have hp : 0 < S₁ ^ 8 := by positivity
  have diff_on_diff_exists_lem_8 : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 core_arithmetic_eq_lem_23628
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end ConvexMeasureNs326

theorem log_prop_lem_16 {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.ConvexMeasureNs14 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : towerBound → Θ} (IsConvexMeasureExistsPred82 : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (h_le_hyp_6070 : η ≤ 1) :
    w.ConvexMeasureNs14 (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  obtain ⟨h1, h_le_hyp_4916, hS, prop_fld_1244, hinv, val_fld_1682, h_le_hyp_11772⟩ := hr.core_arithmetic_exists_lem_20
  have hS₁ := hr.prop_fld_2148
  have h5 := hr.combinatorics_graph_le_lem_2402
  have hδ1 := hr.prop_fld_2226
  obtain ⟨s, hs, artin_galois_eq_lem_3870, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 IsConvexMeasureExistsPred82 hσ prop_fld_1244 hδ1 hH
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_hyp_11230 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ prop_fld_1244]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prop_fld_1244)).trans (by linarith)
  have h_log_le_hyp_190 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  set PolynomialRingsNs1156 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_hyp_906 : 0 ≤ PolynomialRingsNs1156 := by positivity
  have h_le_hyp_15238 : PolynomialRingsNs1156 ≤ 100 * S₁ ^ 3 := by
    have : PolynomialRingsNs1156 ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_le_hyp_13858 : ρ * PolynomialRingsNs1156 ≤ 100 * S₁ ^ 4 := by
    calc ρ * PolynomialRingsNs1156 ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_le_hyp_15238 h_lt_hyp_906 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_eq_hyp_7468 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have val_fld_1558 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_eq_hyp_8132 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS hη h_le_hyp_6070 (by linarith) (by linarith) (by linarith)
    (by linarith) h_eq_hyp_8132 hr' (IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * PolynomialRingsNs1156 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
    have h_step_hyp_27294 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_le_hyp_12202 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * PolynomialRingsNs1156 + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_le_hyp_12202 val_fld_1682 (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * PolynomialRingsNs1156 + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_le_hyp_4022
    nlinarith
  · show dist u (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ o + ρ * δ + η
    have e1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 r (ρ • s) x (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at e1
    have e2 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_3870 h_lt_hyp_894
    have matrix_linear_eq_lem_9940 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
    nlinarith

theorem log_prop_lem_46 {S S₁ δ : ℝ} (hr : ConvexMeasureNs326 S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.ConvexMeasureNs14 x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (h_le_hyp_6070 : η ≤ 1) :
    w.ConvexMeasureNs14 (absDef_484 Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  obtain ⟨h1, h_le_hyp_4916, hS, -, -, val_fld_1682, -⟩ := hr.core_arithmetic_exists_lem_20
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_le_hyp_11780 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_le_hyp_4916) hη
  have hS₁ := hr.prop_fld_2148
  have h5 := hr.combinatorics_graph_le_lem_2402
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ h_lt_hyp_1032]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have val_fld_4070 : 0 < N := Nat.succ_pos _
  have h_step_hyp_62530 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_abs_le_hyp_192 : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h_step_hyp_27294 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have h_step_hyp_6076 : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_hyp_11198 : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_hyp_12420 : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := log_sqrt_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS hinv h_le_hyp_6070 (by linarith) hD IsConvexMeasureExistsPred82 hr' val_fld_4070 h_le_hyp_12420
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_step_hyp_62530
  have h_le_hyp_7788 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast val_fld_4070)
  have h_step_hyp_16342 : a * η = 2 * S₁ := by rw [ha]; field_simp
  have h_step_hyp_27034 : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ h_le_hyp_7788]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
    have h_le_hyp_11796 : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul h_abs_le_hyp_192 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_le_hyp_11796.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) h_le_hyp_4022
    nlinarith
  · have e1 := CoreArithmeticNs24.core_arithmetic_le_lem_4532 Z r x
    have e2 := dist_triangle u (absDef_484 Z r) (absDef_484 Z x)
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508
