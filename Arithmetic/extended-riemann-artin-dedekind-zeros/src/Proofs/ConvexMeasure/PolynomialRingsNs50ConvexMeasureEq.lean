module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem convex_measure_eq_lem_2090 {c : towerBound → Δ} (hc : Loc c) (ρ : ℝ≥0) : ConvexMeasureConeNs2 c (ρ • IsMvpolyPolyIdealEqZeroPred12 W c) :=
  (closed_abs_eq_lem_2 c).1.smul ρ _ (convex_measure_eq_lem_6708 hc)

theorem combinatorics_graph_eq_lem_170 : ConvexMeasureConeNs14 (0 : W.M.F) := fun p _ => by simp

theorem convex_measure_eq_lem_4332 {c : towerBound → Δ} (hc : Loc c) (ρ : ℝ≥0) : ConvexMeasureConeNs14 (ρ • IsMvpolyPolyIdealEqZeroPred12 W c) :=
  (convex_measure_eq_lem_3042 hc).smul ρ

theorem convex_measure_eq_lem_5800 (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← convex_measure_mem_lem_142, one_smul]

theorem convex_measure_eq_lem_1772 {Z : towerBound → Θ} {c : towerBound → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_step_hyp_16150 : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) (m : ℝ≥0) : (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ⊞₂ m • IsMvpolyPolyIdealEqZeroPred12 W c = x ⊞₂ (1 + m) • IsMvpolyPolyIdealEqZeroPred12 W c := by
  have h := (convex_measure_eq_lem_7626 hZc h_step_hyp_16150 (combinatorics_graph_eq_lem_170 W) (by rwa [convex_measure_eq_lem_2852]) hx (closed_abs_eq_lem_2 Z).1.zero (convex_measure_eq_lem_6708 (W := W) hc)
    (convex_measure_eq_lem_2090 W hc m)).2.2
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] at h
  rw [h, convex_measure_eq_lem_5800]

theorem convex_measure_eq_lem_6594 {Z : towerBound → Θ} {c : towerBound → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_step_hyp_16150 : ConvexMeasureConeNs14 x)
    (hx : ConvexMeasureConeNs2 Z x) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W c) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) = H c := by
  have h := (convex_measure_eq_lem_7626 hZc (combinatorics_graph_eq_lem_170 W) h_step_hyp_16150 (by rwa [convex_measure_eq_lem_2438]) (closed_abs_eq_lem_2 Z).1.zero hx (convex_measure_eq_lem_6708 (W := W) hc)
    (convex_measure_eq_lem_6708 (W := W) hc)).2.1
  rw [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_578, zero_add, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 hc] at h
  exact h

theorem core_arithmetic_le_of_zmod_lem_10 {c : towerBound → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W c)), convex_measure_eq_lem_5852 hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem convex_measure_le_lem_3420 {U : towerBound → Γ} {V : towerBound → Δ} {Z : towerBound → Θ} (hU : Loc U) (hV : Loc V) (IsConvexMeasureExistsPred82 : Loc Z)
    (hUV : Indep U V) (h_step_hyp_51548 : Indep (mvpoly_poly_eq_lem_28 Z U) V) {a x : W.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (matrix_linear_eq_zero_lem_1192 : 0 ≤ e') (h_le_hyp_1604 : H U ≤ T) (val_fld_5230 : H V ≤ T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W V) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W V) ≤ e) (h_step_hyp_18170 : tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 U V)) ≤ e')
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W U) + e') :
    tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, h_eq_hyp_6198⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have val_fld_1682 : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, h_eq_hyp_6198, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, h_abs_hyp_162⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le val_fld_1682, by rw [NNReal.coe_sub val_fld_1682, NNReal.coe_one, h_eq_hyp_6198]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have h_eq_hyp_7358 := convex_measure_eq_zero_lem_1022 (W := W) hUV
  have h_le_hyp_10746 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W U) := convex_measure_eq_lem_3042 hU
  have h_finrank_le_hyp_134 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W V) := convex_measure_eq_lem_3042 hV
  have hfU : ConvexMeasureConeNs2 U (IsMvpolyPolyIdealEqZeroPred12 W U) := convex_measure_eq_lem_6708 hU
  have h_cont_hyp_40 : ConvexMeasureConeNs2 V (IsMvpolyPolyIdealEqZeroPred12 W V) := convex_measure_eq_lem_6708 hV
  have h_le_hyp_1232 : 0 ≤ H U := log_le_lem_1278 U
  have h_le_hyp_6732 : 0 ≤ H V := log_le_lem_1278 V
  have val_fld_2864 : 0 ≤ T := h_le_hyp_1232.trans h_le_hyp_1604
  have hsplit : (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) ⊞₂ m • (IsMvpolyPolyIdealEqZeroPred12 W U) = l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 U V) := by
    have h := (convex_measure_eq_lem_7626 hUV h_le_hyp_10746 (h_le_hyp_10746.smul m) (by rw [convex_measure_eq_lem_5800]; exact h_le_hyp_10746.smul _) hfU
      ((closed_abs_eq_lem_2 U).1.smul m _ hfU) ((closed_abs_eq_lem_2 V).1.smul l _ h_cont_hyp_40) (closed_abs_eq_lem_2 V).1.zero).2.2
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852, convex_measure_eq_lem_5800, hlm] at h
    rw [h, h_eq_hyp_7358.1, convex_measure_eq_lem_5054]
  have h_le_hyp_8424 : tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := convex_measure_le_lem_3684 a (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) (m • (IsMvpolyPolyIdealEqZeroPred12 W U))
    rw [hsplit, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h_eq_hyp_6198, h_abs_hyp_162] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left h_step_hyp_18170 (by linarith)
    nlinarith
  have hng : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, h_eq_hyp_7358.2, convex_measure_eq_lem_5852 hU, mul_pow, convex_measure_eq_lem_5852 hV, h_eq_hyp_6198]
    ring
  have h_supp_subset_hyp_32 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) ^ 2 = H V := convex_measure_eq_lem_5852 hV
  have h_log_le_hyp_542 : 2 * Λ * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) - Λ * H V) ≤ H U := by
    have hG := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V)
    have hN := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W V)
    have hsq : (2 * Λ * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← h_supp_subset_hyp_32]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) h_le_hyp_6732) h_le_hyp_1232
    have hL : 0 ≤ 2 * Λ * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have h_le_hyp_10214 : 2 * Λ * (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [h_le_hyp_10214]
  have h1 : tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U) + Λ * tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have := convex_measure_le_lem_3684 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U) (l • (IsMvpolyPolyIdealEqZeroPred12 W V))
    rwa [convex_measure_eq_lem_5064, h_eq_hyp_6198] at this
  have h2 : tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) := by
    have := convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) a
    rw [dist_comm, convex_measure_le_lem_3588, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V)] at this
    linarith
  have h_step_hyp_60496 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z U) x := hx.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z U)
  have h_step_hyp_8810 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z U) (IsMvpolyPolyIdealEqZeroPred12 W U) := hfU.mono (CombinatoricsGraphNs104.inj_eq_lem_156 Z U)
  have h_eq_hyp_3228 := h_step_hyp_51548.symm
  have h5 : tensorLiouvilleDef_126 (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U) = tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W U) := by
    have h := (convex_measure_eq_lem_7626 h_eq_hyp_3228 h_finrank_le_hyp_134 (combinatorics_graph_eq_lem_170 W) (by rwa [convex_measure_eq_lem_2852]) h_cont_hyp_40 (closed_abs_eq_lem_2 V).1.zero h_step_hyp_60496 h_step_hyp_8810).2.1
    rwa [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add, convex_measure_eq_lem_5090] at h
  have core_arithmetic_eq_lem_23628 : tensorLiouvilleDef_126 (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W V) = H V := by
    have h := (convex_measure_eq_lem_7626 h_eq_hyp_3228 h_finrank_le_hyp_134 h_finrank_le_hyp_134 (by rw [show (IsMvpolyPolyIdealEqZeroPred12 W V) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V) = (1 + 1 : ℝ≥0) • (IsMvpolyPolyIdealEqZeroPred12 W V) by rw [← convex_measure_mem_lem_142, one_smul]]; exact h_finrank_le_hyp_134.smul _) h_cont_hyp_40 h_cont_hyp_40 h_step_hyp_60496
      (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 Z U)).1.zero).2.1
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero, convex_measure_eq_zero_lem_266, h_supp_subset_hyp_32, convex_measure_eq_lem_5090] at h
  have h_sum_hyp_338 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U) ≤ Real.sqrt T := core_arithmetic_le_of_zmod_lem_10 W hU h_le_hyp_1604
  have h_eq_hyp_2854 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ Real.sqrt T := core_arithmetic_le_of_zmod_lem_10 W hV val_fld_5230
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : tensorLiouvilleDef_126 (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U) ≤ tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W U) + Real.sqrt T * e := by
    have h := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 W U) (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V))
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U) * dist (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_sum_hyp_338 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W U), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W U)] at h
    linarith [(abs_le.mp h).1]
  have h_mem_hyp_2414 : tensorLiouvilleDef_126 (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤ tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W V) + Real.sqrt T * e := by
    have h := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 W V) (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V))
    have h' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) * dist (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (x ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_eq_hyp_2854 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [core_arithmetic_eq_lem_23628] at h_mem_hyp_2414
  have h_le_hyp_6032 : Λ * H V ≤ Λ * tensorLiouvilleDef_126 (a ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W V)) (IsMvpolyPolyIdealEqZeroPred12 W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_hyp_2414 (by linarith)
  have h_le_hyp_6862 : 0 < 2 * Λ := by linarith
  have hq : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W U ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W V) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ h_le_hyp_6862]; nlinarith
  nlinarith

theorem sqrt_abs_le_lem_6 {c : towerBound → Δ} {Z : towerBound → Θ} (hc : Loc c) (IsConvexMeasureExistsPred82 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_16150 : ConvexMeasureConeNs14 x') (hfix : ConvexMeasureConeNs2 Z x') {e e' T : ℝ}
    (h_ne_zero_hyp_124 : H c ≤ T) (hna : norm_integral_eq_of_measurable_lem a ≤ 2 * Real.sqrt T) (hnx : norm_integral_eq_of_measurable_lem x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ≤ e) (hn : |norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem x' ^ 2| ≤ e') :
    |tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 = H c := convex_measure_eq_lem_5852 hc
  have val_fld_2864 : 0 ≤ T := (log_le_lem_1278 c).trans h_ne_zero_hyp_124
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt val_fld_2864
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : tensorLiouvilleDef_126 x' (IsMvpolyPolyIdealEqZeroPred12 W c) = 0 := convex_measure_eq_zero_lem_192 hZc h_step_hyp_16150 hfix (convex_measure_eq_lem_6708 hc)
  have hA := convex_measure_le_lem_3988 a (IsMvpolyPolyIdealEqZeroPred12 W c)
  have hB := convex_measure_le_lem_3988 x' (IsMvpolyPolyIdealEqZeroPred12 W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) - norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) 0).trans hd
  have hB0 := convex_measure_eq_zero_lem_728 (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)
  have h_ne_zero_hyp_1368 := convex_measure_eq_zero_lem_728 (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)
  have val_fld_5392 : norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ≤ 3 * Real.sqrt T := by
    have hx2 : norm_integral_eq_of_measurable_lem x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (convex_measure_eq_zero_lem_728 x') (by positivity)
      nlinarith
    have val_fld_2436 : norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) + norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have h_eq_hyp_322 : |norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 - norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 - norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 =
        (norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) - norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)) * (norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) + norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg h_ne_zero_hyp_1368 hB0)]
    exact mul_le_mul hAB hsum (add_nonneg h_ne_zero_hyp_1368 hB0) he
  have h2 : 2 * tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c) =
      (norm_integral_eq_of_measurable_lem (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 - norm_integral_eq_of_measurable_lem (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2) - (norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := abs_le.mp h_eq_hyp_322
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem convex_measure_le_of_sqrt_abs_lem {c : towerBound → Δ} {Z : towerBound → Θ} (hc : Loc c) (IsConvexMeasureExistsPred82 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_16150 : ConvexMeasureConeNs14 x') (hfix : ConvexMeasureConeNs2 Z x') {e e' T : ℝ}
    (h_ne_zero_hyp_124 : H c ≤ T) (hna : norm_integral_eq_of_measurable_lem a ≤ 2 * Real.sqrt T) (hnx : norm_integral_eq_of_measurable_lem x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ≤ e) (hn : |norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 = H c := convex_measure_eq_lem_5852 hc
  have h_mem_hyp_2840 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W c) (IsMvpolyPolyIdealEqZeroPred12 W c) = H c := by rw [convex_measure_eq_zero_lem_266, hH]
  have hx0 : tensorLiouvilleDef_126 x' (IsMvpolyPolyIdealEqZeroPred12 W c) = 0 := convex_measure_eq_zero_lem_192 hZc h_step_hyp_16150 hfix (convex_measure_eq_lem_6708 hc)
  have h_le_hyp_9262 : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have h_abs_hyp_162 : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_exists_hyp_268 := convex_measure_eq_lem_1772 W hc hZc h_step_hyp_16150 hfix (ρ - 1)
  rw [h_le_hyp_9262] at h_exists_hyp_268
  have hP : tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) + ((ρ : ℝ) - 1) * tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (IsMvpolyPolyIdealEqZeroPred12 W c) ≤
      tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) := by
    have := convex_measure_le_lem_3684 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ((ρ - 1) • IsMvpolyPolyIdealEqZeroPred12 W c)
    rwa [h_exists_hyp_268, convex_measure_eq_lem_5064, h_abs_hyp_162] at this
  have hQ : tensorLiouvilleDef_126 a (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) + ρ * H c ≤ tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) := by
    have := convex_measure_le_lem_3684 (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) a (ρ • IsMvpolyPolyIdealEqZeroPred12 W c)
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W c), convex_measure_eq_lem_6594 W hc hZc h_step_hyp_16150 hfix] at this
    rw [convex_measure_eq_lem_500 a, convex_measure_eq_lem_500 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c)]
    exact this
  have hR : tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c) + ρ * H c ≤ tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (IsMvpolyPolyIdealEqZeroPred12 W c) := by
    have := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W c) a (ρ • IsMvpolyPolyIdealEqZeroPred12 W c)
    rw [convex_measure_eq_lem_5064, h_mem_hyp_2840] at this
    rw [convex_measure_eq_lem_500 a, convex_measure_eq_lem_500 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * tensorLiouvilleDef_126 (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (IsMvpolyPolyIdealEqZeroPred12 W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : norm_integral_eq_of_measurable_lem a ^ 2 + tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c) - 2 * Real.sqrt T * e ≤ tensorLiouvilleDef_126 a (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) := by
    have h1 := convex_measure_le_lem_3684 a a (IsMvpolyPolyIdealEqZeroPred12 W c)
    rw [convex_measure_eq_zero_lem_266] at h1
    have h2 := convex_measure_le_lem_66 a (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c)
    have h3 : norm_integral_eq_of_measurable_lem a * dist (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have h_step_hyp_62530 : norm_integral_eq_of_measurable_lem (a ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 = norm_integral_eq_of_measurable_lem a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * tensorLiouvilleDef_126 a (IsMvpolyPolyIdealEqZeroPred12 W c)) := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, mul_pow, hH]
  have h_abs_le_hyp_118 : norm_integral_eq_of_measurable_lem (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 = norm_integral_eq_of_measurable_lem x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, mul_pow, hH, hx0]; ring
  rw [abs_le_lem_16, h_step_hyp_62530, h_abs_le_hyp_118]
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := abs_le.mp hn
  nlinarith

theorem convex_measure_eq_lem_3472 {X : towerBound → Γ} {c : towerBound → Δ} (hX : Loc X) (hc : Loc c) (h_card_eq_hyp_30 : Indep X c)
    {x x' : W.M.F} (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (h_step_hyp_17530 : ConvexMeasureConeNs14 x') (h_step_hyp_7506 : ConvexMeasureConeNs14 (x ⊞₂ x')) (hx : ConvexMeasureConeNs2 X x) (hx' : ConvexMeasureConeNs2 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) = dist x x' := by
  have h := (convex_measure_eq_lem_7626 h_card_eq_hyp_30 h_step_hyp_16150 h_step_hyp_17530 h_step_hyp_7506 hx hx' (convex_measure_eq_lem_2090 W hc ρ) (convex_measure_eq_lem_2090 W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) (x' ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem convex_measure_eq_lem_3932 {X : towerBound → Γ} {c : towerBound → Δ} (hX : Loc X) (hc : Loc c) (h_card_eq_hyp_30 : Indep X c)
    {x : W.M.F} (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 X x) (ρ : ℝ≥0) :
    absDef_484 X (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 W c) = x := by
  have hk : IsConvexMeasureEqPred184 (fun _ : towerBound => ()) c := fun _ _ _ => rfl
  have h1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 X fun _ : towerBound => ()) X := fun _ _ h => by simp [mvpoly_poly_eq_lem_28, h]
  rw [convex_measure_eq_lem_4194 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 X (fun _ : towerBound => ())) h1, convex_measure_eq_lem_5218 h_card_eq_hyp_30 hk h_step_hyp_16150 hx (convex_measure_eq_lem_2090 W hc ρ),
    convex_measure_iff_lem_194, (convex_measure_iff_lem_368 _).mp (convex_measure_eq_lem_4332 W hc ρ), convex_measure_eq_lem_2852]

end ArtinDedekindLSeries.PolynomialRingsNs50
