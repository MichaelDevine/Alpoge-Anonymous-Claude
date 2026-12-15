module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1388ArtinGaloisDisjoint
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmodPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1256ConvexMeasureLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem combinatorics_graph_le_lem_520 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] (x y : Y) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = norm_integral_eq_of_measurable_lem y := by rw [dist_comm, convex_measure_le_lem_3588]
  have h3 : norm_integral_eq_of_measurable_lem (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : norm_integral_eq_of_measurable_lem x = dist x 0 := rfl
  linarith

private theorem abs_le_lem_1914 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem b ^ 2| ≤ δ * (2 * norm_integral_eq_of_measurable_lem a + δ) := by
  have h1 : |norm_integral_eq_of_measurable_lem a - norm_integral_eq_of_measurable_lem b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := convex_measure_eq_zero_lem_728 a
  have hb := convex_measure_eq_zero_lem_728 b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem b ^ 2 = (norm_integral_eq_of_measurable_lem a - norm_integral_eq_of_measurable_lem b) * (norm_integral_eq_of_measurable_lem a + norm_integral_eq_of_measurable_lem b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ norm_integral_eq_of_measurable_lem a + norm_integral_eq_of_measurable_lem b)]
  have h2 : norm_integral_eq_of_measurable_lem a + norm_integral_eq_of_measurable_lem b ≤ 2 * norm_integral_eq_of_measurable_lem a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem polynomial_rings_lt_lem_220 {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (prop_fld_1244 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have val_fld_2864 : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
  have h_eq_hyp_322 : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have h_sum_hyp_338 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_le_hyp_3612 := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he val_fld_2864.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have h_step_hyp_19990 : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul h_sum_hyp_338 hδ prop_fld_1244 val_fld_2864.le
  constructor <;> nlinarith

private theorem convex_measure_prop_of_log_zmod_lem_22 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {s : CoreArithmeticNs3364} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (B₀ : towerBound → ZMod Q₀) (X : towerBound → ZMod q) (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X))
    (h_step_hyp_4534 : (q : ℝ) ≤ Q₀) (diff_on_diff_exists_lem_8 : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)
      (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ δ)
    (h_step_hyp_22042 : tensorLiouvilleDef_126 (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ ε) (hε : 0 ≤ ε) :
    |norm_integral_eq_of_measurable_lem (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) ^ 2 - sumIntegralDef s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      IsPrimeSumIntegralNeZeroPred s.n a - 200 * s.e * s.T - √s.T * δ ≤
        tensorLiouvilleDef_126 (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ∧
      tensorLiouvilleDef_126 (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤
        tensorLiouvilleDef_126 (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := convex_measure_iff_lem_102.1 hBX
  obtain ⟨hV, h_le_hyp_10942⟩ : MatrixLinearNs1134 (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ∧ Indep (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) X :=
    Indep.wittSubspaceDef_454 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X) with h_step_hyp_56340
  set u := J₀.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ with hu
  set ζ := absDef_484 X u with hζ
  have hT := s.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < s.T := by linarith
  have h_sum_hyp_338 := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt val_fld_2864.le
  have he := s.polynomial_rings_lt_lem_40
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have h_le_hyp_3870 : H B₀ = Real.log Q₀ := by rw [MatrixLinearNs1134.H hB, ZMod.card]
  have h_cont_hyp_184 : H X = Real.log q := by rw [MatrixLinearNs1134.H hX, ZMod.card]
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_log_le_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_le_hyp_266 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) h_step_hyp_4534
  have hnB : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ^ 2 = Real.log Q₀ := by rw [convex_measure_eq_lem_5852 hB.1, h_le_hyp_3870]
  have h_le_hyp_11888 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ^ 2 = Real.log q := by rw [convex_measure_eq_lem_5852 hX.1, h_cont_hyp_184]
  have h_step_hyp_38106 : ConvexMeasureConeNs2 X ζ := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 u).1
  have h_step_hyp_26498 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ζ = 0 := by
    have h := (convex_measure_eq_lem_7626 hi (convex_measure_eq_lem_3042 hB.1) CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170 (by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3042 hB.1)
      (convex_measure_eq_lem_6708 hB.1) ((closed_abs_eq_lem_2 B₀).1.zero) ((closed_abs_eq_lem_2 X).1.zero) h_step_hyp_38106).2.1
    simpa using h
  have hcomm : ζ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ := convex_measure_eq_lem_5090 _ _
  have h_step_hyp_54430 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + norm_integral_eq_of_measurable_lem ζ ^ 2 := by
    rw [convex_measure_le_lem_3988, h_step_hyp_26498, hnB]; ring
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u ^ 2 = norm_integral_eq_of_measurable_lem (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * tensorLiouvilleDef_126 (J₀.Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) := by
    rw [hu, convex_measure_le_lem_3988, hnB]
  have hd' : dist u (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := abs_le_lem_1914 hd'
  rw [h_step_hyp_54430] at hr
  have matrix_eq_zero_lem_168 := J₀.abs_le_of_zmod_lem w hV
  have h_exists_hyp_54 := J₀.abs_le_lem_2132 w hV
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := J₀.convex_measure_le_of_zmod_lem_148 w hV hB.1 (by rw [h_le_hyp_3870]; linarith)
  have h_lt_hyp_256 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have h_step_hyp_30182 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ √s.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), h_le_hyp_11888]; exact Real.sqrt_le_sqrt (by linarith)
  have h_nat_deg_hyp_74 : norm_integral_eq_of_measurable_lem u ≤ 3 * √s.T := by
    have := combinatorics_graph_le_lem_520 (J₀.Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)
    rw [← hu] at this
    linarith
  have hr' : |norm_integral_eq_of_measurable_lem u ^ 2 - (Real.log Q₀ + norm_integral_eq_of_measurable_lem ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at matrix_eq_zero_lem_168 hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (mvpoly_poly_eq_lem_28 B₀ X) := hBX.1
    have h_step_hyp_12104 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := (convex_measure_eq_zero_lem_1022 hi).1
    have h_step_hyp_22790 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := by
      rw [← (convex_measure_eq_zero_lem_1022 h_le_hyp_10942).1]
      refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [h_step_hyp_56340, mvpolyPolyDef_12, core_arithmetic_iff_lem_206] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [h_step_hyp_56340, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
        rw [h.1, h.2]
    have mvpoly_poly_tot_deg_le_lem_206 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = Real.log Q₀ + tensorLiouvilleDef_126 ζ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
      have h2 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) := by
        have h2' := (convex_measure_eq_lem_3042 (W := w.A.toConvexMeasureNs210) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← convex_measure_mem_lem_142, one_smul]
        rwa [e2] at h2'
      have h := (convex_measure_eq_lem_7626 hi (convex_measure_eq_lem_3042 hB.1) (convex_measure_eq_lem_3042 hB.1) h2 (convex_measure_eq_lem_6708 hB.1) (convex_measure_eq_lem_6708 hB.1) h_step_hyp_38106 (convex_measure_eq_lem_6708 hX.1)).2.1
      rw [h, convex_measure_eq_zero_lem_266, hnB]
    have h_le_hyp_15198 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) = Real.log Q₀ := by
      rw [convex_measure_eq_lem_470 hLP (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1), h_le_hyp_3870]
    have hsup : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (J₀.Y V) + tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) u := convex_measure_le_lem_3684 _ _ _
    have h_step_hyp_62976 := convex_measure_le_lem_3684 (J₀.Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)
    have eA : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (J₀.Y V) = tensorLiouvilleDef_126 (J₀.Y V) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by rw [convex_measure_eq_lem_500, h_step_hyp_22790]
    have h_sum_hyp_258 := J₀.abs_le_of_zmod_lem_4 w hV
    have hJX := J₀.convex_measure_le_of_zmod_lem_148 w hV hX.1 (by rw [h_cont_hyp_184]; linarith)
    have h_le_hyp_10786 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) ≤ √s.T := by
      rw [h_step_hyp_12104, ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_le_lem_3988, hnB, h_le_hyp_11888, (convex_measure_eq_zero_lem_1022 hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have matrix_linear_mem_of_ideal_lem_42 := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) u (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ)
    have h_abs_hyp_112 : |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) u - tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      matrix_linear_mem_of_ideal_lem_42.trans (mul_le_mul h_le_hyp_10786 hd' dist_nonneg h_sum_hyp_338)
    have polynomialRingsDef_244 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B₀ X)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ) = Real.log Q₀ + tensorLiouvilleDef_126 ζ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
      rw [convex_measure_eq_lem_500, h_step_hyp_12104, mvpoly_poly_tot_deg_le_lem_206]
    rw [abs_le] at h_sum_hyp_258 h_abs_hyp_112
    linarith [h_sum_hyp_258.1, h_abs_hyp_112.1]
  · have h_step_hyp_20834 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = tensorLiouvilleDef_126 ζ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := ConvexMeasureNs878.convex_measure_eq_lem_3396 hi (convex_measure_eq_lem_3042 hB.1) (convex_measure_eq_lem_6708 hB.1) h_step_hyp_38106 (convex_measure_eq_lem_6708 hX.1)
    have matrix_linear_mem_of_ideal_lem_42 := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) u (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ)
    have h_abs_hyp_112 : |tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) u - tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      matrix_linear_mem_of_ideal_lem_42.trans (mul_le_mul h_step_hyp_30182 hd' dist_nonneg h_sum_hyp_338)
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) u, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀ ⊞₂ ζ), h_step_hyp_20834] at h_abs_hyp_112
    rw [abs_le] at h_abs_hyp_112
    linarith [h_abs_hyp_112.1]

private theorem convex_measure_le_lem_2216 {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (prop_fld_1244 : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have h_sum_hyp_338 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul h_sum_hyp_338 hδ prop_fld_1244 val_fld_2864.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have matrix_linear_eq_lem_9940 : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) val_fld_2864]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem convex_measure_le_of_log_zmod_lem_18 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {s : CoreArithmeticNs3364} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (B₀ : towerBound → ZMod Q₀) (X : towerBound → ZMod q) (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    tensorLiouvilleDef_126 (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤
      IsPrimeSumIntegralNeZeroPred s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := convex_measure_iff_lem_102.1 hBX
  obtain ⟨-, -, hi'⟩ := convex_measure_iff_lem_102.1 hBX.swap
  have hV : MatrixLinearNs1134 (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) :=
    (Indep.wittSubspaceDef_454 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, h_step_hyp_35894, hoff⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hX hi'
  have htop : B.top w.A.toConvexMeasureNs210 = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := h_step_hyp_35894.top
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, convex_measure_eq_lem_5852 hX.1, MatrixLinearNs1134.H hX, ZMod.card]
    exact hq
  have h1 := J₀.convex_measure_le_of_zmod_lem_84 w hV B h_step_hyp_16176
  have h_eq_hyp_3362 : B.top w.A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := B.matrix_linear_eq_lem_3368
  have h2 := convex_measure_le_lem_3684 (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) (B.top w.A.toConvexMeasureNs210)
    (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
  rw [h_eq_hyp_3362, convex_measure_eq_zero_lem_128, htop] at h2
  have h3 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)
  have h4 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = 0 := by
    have hk : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) :=
      WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (convex_measure_eq_lem_6708 hB.1) hoff)
    have h5 := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 B.matrix_linear_eq_lem_3368 _).1 hk
    have h0 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = 0 := (convex_measure_eq_zero_lem_1022 hi).2
    rw [htop] at h5
    linarith
  rw [convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X))),
    convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀), h4,
    convex_measure_eq_lem_500 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)] at h3
  linarith

theorem log_abs_zmod_le_lem (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (B₀ : towerBound → ZMod Q₀) (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X) →
        |norm_integral_eq_of_measurable_lem (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) ^ 2 - sumIntegralDef s.n a a| ≤ 1 / s.T ∧
        |tensorLiouvilleDef_126 (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - IsPrimeSumIntegralNeZeroPred s.n a| ≤
          1 / s.T ∧
        w.ConvexMeasureNs14 (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := log_zmod_le_lem hS 4
  obtain ⟨cF, hFi⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ h_closed_hyp_32 Q₀ _ hQ h_log_hyp_64 J₀ B₀ X hBX
  have hT := s.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ s.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ val_fld_5822 hj
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_step_hyp_55480 : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 j hj) polynomial_rings_eq_lem_1442).trans hQ
  have hd := hSt w s g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) Q₀ (h_step_hyp_55480 cS (by omega)) h_log_hyp_64 J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, hq, h_log_hyp_70⟩ := h_closed_hyp_32
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_step_hyp_22042 := hFi w s g (ConvexMeasureNs326.mono (by omega) hR) ((pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hG) q₀ hq₀ h_le_hyp_7478
    l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q
    ((mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 cF (by omega)) (by positivity)).trans hq) Q₀ (h_step_hyp_55480 10 (by omega)) h_log_hyp_64
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have h_le_hyp_5278 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (deriv_coeff_nat_deg_le_lem_6 5 (by omega)))
  have h_lt_hyp_2108 : s.e ≤ (s.T ^ 4)⁻¹ :=
    h_le_hyp_5278.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_step_hyp_4534 : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right polynomial_rings_eq_lem_1442 (one_le_pow₀ val_fld_5822)).trans hQ
  obtain ⟨hn, hlo, mvpoly_poly_ideal_exists_lem_42⟩ := convex_measure_prop_of_log_zmod_lem_22 J₀ B₀ X hBX h_step_hyp_4534 h_log_hyp_64 hd h_step_hyp_22042 (by positivity)
  have h_log_le_hyp_954 : Real.log q ≤ s.T ^ 2 := by nlinarith
  have h_eq_hyp_9392 := convex_measure_le_of_log_zmod_lem_18 w J₀ B₀ X hBX h_log_le_hyp_954
  obtain ⟨h_eq_hyp_6010, h_step_hyp_22970⟩ := polynomial_rings_lt_lem_220 hT h_lt_hyp_2108 (by positivity) le_rfl le_rfl
  have h_eq_hyp_1628 := convex_measure_le_lem_2216 hT h_le_hyp_5278 (by positivity) le_rfl
  refine ⟨hn.trans h_eq_hyp_6010, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h_le_hyp_12298 : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hG)
  have matrix_linear_eq_lem_6442 : s.e ≤ (s.T ^ 2)⁻¹ :=
    h_le_hyp_5278.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  exact ArtinDedekindLSeries.ConvexMeasureNs1256.convex_measure_prop_of_log_zmod_lem_10 w s h_le_hyp_12298 matrix_linear_eq_lem_6442 h_log_hyp_64 J₀ B₀ X hBX

end ArtinDedekindLSeries.ConvexMeasureNs1388
