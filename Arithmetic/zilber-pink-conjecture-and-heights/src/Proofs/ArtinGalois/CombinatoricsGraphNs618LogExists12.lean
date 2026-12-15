module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExists12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem log_exists_lem_12 {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, h_eq_hyp_5348⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, abs_exists_lem_270⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, matrix_det_le_of_cont_lem⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← h_eq_hyp_5348]
  have h_le_hyp_11494 : 0 < σ := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h_le_hyp_4022 : 0 ≤ L := h_eq_hyp_5348 ▸ Real.log_nonneg core_arithmetic_eq_lem_1284
  have h_exp_hyp_44 : Real.exp L = σ / δ := h_eq_hyp_5348 ▸ Real.exp_log (by positivity)
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_lt_hyp_880 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [abs_exists_lem_270]; push_cast; linarith
  have h_mem_hyp_2372 : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [abs_exists_lem_270]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast schemes_curves_mem_lem_272
  have ha0 : 0 < a := by rw [matrix_det_le_of_cont_lem]; positivity
  have matrix_linear_eq_lem_2406 : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [matrix_det_le_of_cont_lem, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, schemes_curves_mem_lem_272, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [matrix_linear_eq_lem_2406]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, matrix_linear_eq_lem_2406]
    have h_ne_zero_hyp_1294 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, h_exp_hyp_44] at this
      nlinarith
    have core_arithmetic_eq_lem_17526 : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have h_exp_le_hyp_132 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, h_exp_hyp_44]
        ring
      linarith
    have h_le_hyp_14880 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have h_eq_hyp_5498 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have h_le_hyp_11230 : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have matrix_linear_exists_lem_1318 : 0 < t := by positivity
    have h_abs_lt_hyp_28 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [h_le_hyp_11230]; ring
    rw [h_abs_lt_hyp_28]
    have val_fld_1674 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have matrix_linear_eq_lem_6442 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [matrix_det_le_of_cont_lem]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem prime_le_of_log_lem_2 (w : CombinatoricsGraphNs232 L) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : norm_integral_eq_of_measurable_lem (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.artinGaloisDef_1328 * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, schemes_curves_mem_lem_272, polynomial_rings_eq_lem_148, hra⟩ := log_exists_lem_12 hσ hδ hδ₁
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := by have := w.val_fld_6436.hundred; linarith
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := w.W.mass
  have h_eq_hyp_8354 : (w.W.F x).integrable_integral_eq_of_tendsto_lem = 0 := ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (convex_measure_eq_lem_858 hx)
  have h_abs_le_hyp_62 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have h_step_hyp_7168 : (a' : ℝ) = a := rfl
  have h_lt_hyp_2124 : 0 < a' := by rw [← NNReal.coe_pos, h_step_hyp_7168]; exact ha0
  obtain ⟨hfin, hD⟩ := w.val_fld_6436.coreArithmeticDef_2316 x (δ / 3) 0 h_abs_le_hyp_62 a' hx
  set z := ((w.W.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62).convex_measure_le_lem_8 a' with hz
  have hR : ConvexMeasureExactNs z (a' : ℝ) := convex_measure_eq_lem_1712 a' _
  have log_height_finrank_le_lem_62 := AnalyticZeroFree.Field.Ext.IsRat.matrix_linear_eq_lem_3254 hfin hR
  have h_step_hyp_26082 : dist (w.W.F x) ((w.W.F x).convex_measure_le_lem_8 a') ≤ δ / 2 := by
    have h := ConvexMeasureExactNs2.convex_measure_le_lem_1708 (convex_measure_eq_lem_3174 hx) hn h_lt_hyp_2124 schemes_curves_mem_lem_272
    rw [h_step_hyp_7168] at h
    have h2 : dist (w.W.F x) ((w.W.F x).convex_measure_le_lem_8 a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h polynomial_rings_eq_lem_148
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).convex_measure_le_lem_8 a')]
  have h_eq_hyp_7540 : dist ((w.W.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) h_abs_le_hyp_62 (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).convex_measure_le_lem_8 a') ≤ δ / 3 := by
      have := (FilteredRingGrading.abs_integral_eq_lem_10 a').dist_le_mul ((w.W.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans h_eq_hyp_7540
    have h2 := dist_triangle z ((w.W.F x).convex_measure_le_lem_8 a') (w.W.F x)
    rw [dist_comm ((w.W.F x).convex_measure_le_lem_8 a')] at h2
    linarith
  obtain ⟨hc1, norm_le_lem_26⟩ := MatrixLinearNs370.abs_le_lem_1176 hm z h_eq_hyp_8354
  have hyx : dist z.matrix_linear_eq_lem_3254 (w.W.F x) ≤ δ := by linarith
  refine ⟨z.matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [h_step_hyp_7168]; linarith
  · have : norm_integral_eq_of_measurable_lem (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  h_step_hyp_40126)
  · have h1 : w.zmodZmodDef P z.matrix_linear_eq_lem_3254 = w.toConvexMeasureReductionNs.primeDef_126 (w.convexMeasureDef_482 P hP) z.matrix_linear_eq_lem_3254 := by
      rw [CombinatoricsGraphNs232.zmodZmodDef, dif_pos hP] <;> rfl
    have h2 : w.toConvexMeasureReductionNs.primeDef_126 (w.convexMeasureDef_482 P hP) (w.W.F x) = (w.A.res P).F x :=
      AnalyticZeroFree.Field.ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 w.toConvexMeasureReductionNs (w.convexMeasureDef_482 P hP) x hx
    rw [h1, ← h2]
    exact (AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs _ _ _).trans hyx

theorem prime_le_of_log_lem (w : CombinatoricsGraphNs232 L) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.artinGaloisDef_1328 * (σ + 1)) ∧ dist y (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ δ ∧
      ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P y) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ δ := by
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ σ := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 ≤ σ ^ 2 := by rw [convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact prime_le_of_log_lem_2 w (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82) hσ hδ hδ₁ hn

theorem prime_le_of_log_lem_6 (w : CombinatoricsGraphNs232 L) (I : Finset CombinatoricsGraphNs16) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.artinGaloisDef_1328 * (σ + 1)) ∧ dist y (convexMeasureDef_424 w.W I) ≤ δ ∧
      ∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P y) (convexMeasureDef_424 (w.A.res P) I) ≤ δ := by
  exact prime_le_of_log_lem_2 w (convex_measure_eq_lem_3806 I) hσ hδ hδ₁ hn

end AnalyticZeroFree.Field.Quantitative
