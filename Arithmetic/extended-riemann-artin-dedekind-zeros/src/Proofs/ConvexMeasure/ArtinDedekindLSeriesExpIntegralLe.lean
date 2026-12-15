module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428
public import Proofs.ConvexMeasure.ConvexMeasureNs950ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs950AbelianHeights438
public import Proofs.ConvexMeasure.ConvexMeasureNs950ExpIntegralLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

variable {Γ : Type} [Fintype Γ]

private theorem exp_integral_le_of_abs_lem {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, norm_integral_eq_of_measurable_lem (u i) ≤ c)
    (h_exp_integral_hyp : ∫ t, Real.exp (s * t) ∂(core_arithmetic_prop_lem_1546 Finset.univ u).schemes_curves_eq_lem_2 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(core_arithmetic_prop_lem_1546 Finset.univ u).schemes_curves_eq_lem_2 ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := convex_measure_eq_lem_2252 w.A
  have matrix_linear_le_lem_796 : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2 ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := ConvexMeasureNs950.abelian_heights_prop_lem_438 hm (u i)
    refine ConvexMeasureNs950.exp_integral_le_of_abs_lem_2 (ConvexMeasureNs950.abs_le_lem_1816 hm (hu i).range)
      (by rw [ConvexMeasureNs950.measurable_exp_integral_le_lem]; exact (hu i).mean) ?_ hs
    rw [← FilteredRingGrading.integral_eq_lem_364]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hn i) 2
  rw [h_exp_integral_hyp]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2 ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => matrix_linear_le_lem_796 i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem log_sqrt_eq_lem_2 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) {y : ConvexMeasureNs1988 w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) (hν : coreArithmeticDef_414 y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ h_step_hyp_40824
  obtain ⟨X, hX, u, hu, hdu, h_eq_hyp_2426, hrange, h_eq_hyp_8354, hdist, h_exp_integral_hyp⟩ := ConvexMeasureNs950.card_eq_lem_300 h N X₀ h_step_hyp_40824
  refine convex_measure_prop_lem_428 _ X hX ?_ X₀ h_step_hyp_40824
  have hm := convex_measure_eq_lem_2252 w.A
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have h_eq_hyp_6092 := hr.prop_fld_560
  have h_le_hyp_12680 : 0 < S₁ := by linarith
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_log_le_hyp_826 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_le_hyp_12680]
    linarith [Real.exp_one_lt_d9]
  set B := core_arithmetic_prop_lem_1546 Finset.univ u with h_step_hyp_21066
  set Y := (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with val_fld_4070 | h_le_hyp_1950
  ·
    subst val_fld_4070
    have hB0 : B = 0 := by simp [h_step_hyp_21066, core_arithmetic_prop_lem_1546]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_hyp_1950
  have h_le_hyp_7976 : 1 ≤ S₁ := by linarith
  have h_ne_zero_hyp_1072 : S₁ ≠ 0 := h_le_hyp_12680.ne'
  have h_ne_zero_hyp_1990 : (N : ℝ) ≠ 0 := by linarith
  have h_step_hyp_57098 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have h_step_hyp_56404 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have h_step_hyp_14068 : 0 ≤ R := (hu ⟨0, h_le_hyp_1950⟩).range.convex_measure_le_lem_52 hm
  have h_le_hyp_1724 : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, h_le_hyp_1950⟩)
  have h_step_hyp_24112 : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, norm_integral_eq_of_measurable_lem (u i) ≤ c := fun i => by have := h_eq_hyp_2426 i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with h_step_hyp_2560
  have hs0 : 0 < s := by rw [h_step_hyp_2560]; exact one_div_pos.2 hpos
  have h_lt_hyp_96 : s * R ≤ 1 := by
    rw [h_step_hyp_2560, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have h_supp_mem_hyp_60 : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have h_ne_zero_hyp_1468 : c + 1 ≠ 0 := hc1.ne'
      rw [h_step_hyp_2560, div_pow, mul_pow, h_step_hyp_56404]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [h_supp_mem_hyp_60]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := exp_integral_le_of_abs_lem hu hnc (h_exp_integral_hyp s) (by rw [abs_of_pos hs0]; exact h_lt_hyp_96)
  have hq := exp_integral_le_of_abs_lem hu hnc (h_exp_integral_hyp (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact h_lt_hyp_96)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with h_step_hyp_60652
  have mvpoly_poly_tot_deg_le_lem_206 : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_hyp_57098 (by linarith)) h_log_le_hyp_826
  have val_fld_2864 : 0 ≤ T := by rw [h_step_hyp_60652]; linarith
  have h_sum_hyp_338 : s * T = 9 * Real.log S₁ := by
    rw [h_step_hyp_2560, h_step_hyp_60652, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have h_step_hyp_26082 := ConvexMeasureNs950.exp_le_of_integral_lem hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ val_fld_2864, h_sum_hyp_338] at h_step_hyp_26082
  have h_exp_hyp_60 : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log h_le_hyp_12680]
  have h_mvpoly_poly_eq_hyp_2 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have h_le_hyp_11796 : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR h_step_hyp_14068 h_le_hyp_12680.le
    rw [sq]
    exact this
  have h_le_hyp_7440 : 0 ≤ (N : ℝ) * R := by positivity
  have h_le_hyp_4056 : 0 < S₁ ^ 9 := pow_pos h_le_hyp_12680 9
  set MatrixLinearNs1736 := T.toNNReal with h_eq_hyp_5220
  set ε := dist B (B.convex_measure_le_lem_8 MatrixLinearNs1736) with h_step_hyp_16728
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, h_exp_hyp_60] at h_step_hyp_26082
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 h_le_hyp_4056).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := h_step_hyp_26082
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ h_le_hyp_7440 h_le_hyp_11796 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have polynomial_rings_eq_lem_1442 : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have norm_le_lem_540 : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos h_le_hyp_12680 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ h_le_hyp_7976 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos h_le_hyp_12680 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self polynomial_rings_eq_lem_1442 hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.coeff_nat_deg_sum_iff_lem
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have h_mem_hyp_3828 : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_54058, -⟩ := AnalyticZeroFree.log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => h_mem_hyp_3828) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at core_arithmetic_eq_lem_15176
  have hz := IsRat.convex_measure_le_lem_8 w.witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_15176 MatrixLinearNs1736
  have d2 : dist (v.convex_measure_le_lem_8 MatrixLinearNs1736) (B.convex_measure_le_lem_8 MatrixLinearNs1736) ≤ 1 / S := by
    have := (FilteredRingGrading.abs_integral_eq_lem_10 MatrixLinearNs1736).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have h_cont_hyp_126 : |(v.convex_measure_le_lem_8 MatrixLinearNs1736).integrable_integral_eq_of_tendsto_lem| ≤ 1 / S + ε := by
    have h₁ := FilteredRingGrading.abs_le_lem_2170 hm (v.convex_measure_le_lem_8 MatrixLinearNs1736) B
    rw [h_eq_hyp_8354, sub_zero] at h₁
    have h₂ := dist_triangle (v.convex_measure_le_lem_8 MatrixLinearNs1736) (B.convex_measure_le_lem_8 MatrixLinearNs1736) B
    rw [dist_comm (B.convex_measure_le_lem_8 MatrixLinearNs1736) B] at h₂
    linarith
  have d1 : dist (v.convex_measure_le_lem_8 MatrixLinearNs1736).matrix_linear_eq_lem_3254 (v.convex_measure_le_lem_8 MatrixLinearNs1736) = |(v.convex_measure_le_lem_8 MatrixLinearNs1736).integrable_integral_eq_of_tendsto_lem| := by
    rw [dist_comm]
    exact Heights.CoreArithmeticNs1618.abs_le_lem_2408 hm _
  have h_le_hyp_1344 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_12680.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ h_le_hyp_7976 (by norm_num)
    linarith
  have h_mem_hyp_3180 : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) h_le_hyp_1344
  have h_step_hyp_47216 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have h_step_hyp_1202 : 1 / S₁ ≤ 1 := by rw [div_le_one h_le_hyp_12680]; linarith
  refine ⟨(v.convex_measure_le_lem_8 MatrixLinearNs1736).matrix_linear_eq_lem_3254, hz.mono ?_ ?_, ?_⟩
  · rw [h_eq_hyp_5220, Real.coe_toNNReal _ val_fld_2864, h_step_hyp_60652]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have h_le_hyp_5708 : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ h_le_hyp_11796 h_le_hyp_7440 h_le_hyp_12680.le
      have h_le_hyp_9102 : S₁ ≤ S₁ ^ 3 := le_self_pow₀ h_le_hyp_7976 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, h_le_hyp_5708, h₀, h_le_hyp_9102, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ h_le_hyp_7976 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos h_le_hyp_12680 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos h_le_hyp_12680 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb h_log_hyp_372
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.convex_measure_le_lem_8 MatrixLinearNs1736).matrix_linear_eq_lem_3254 (v.convex_measure_le_lem_8 MatrixLinearNs1736) (B.convex_measure_le_lem_8 MatrixLinearNs1736) B
    have h₄ := dist_triangle (v.convex_measure_le_lem_8 MatrixLinearNs1736).matrix_linear_eq_lem_3254 B Y
    rw [dist_comm (B.convex_measure_le_lem_8 MatrixLinearNs1736) B] at h₃
    linarith only [h₃, h₄, d1, d2, h_cont_hyp_126, hε, h_mem_hyp_3180, h_step_hyp_47216, hdist, h_step_hyp_16728, (one_div_pos.2 h_le_hyp_12680).le]

end PolynomialRingsNs52

end ArtinDedekindLSeries
