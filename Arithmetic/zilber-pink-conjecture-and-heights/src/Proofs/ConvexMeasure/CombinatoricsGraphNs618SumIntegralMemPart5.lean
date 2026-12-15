module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMemZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1284ContSumZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem sum_integral_mem_of_zmod_lem {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, MatrixLinearProductsNs B γ (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (ω v • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ β v • ConvexMeasureFrameNs.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (zmodZmodDef_106 N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  rw [ConvexMeasureNs1284.sum_mem_of_zmod_lem_6 B hγ hI N ω β hy s]
  have hV : FilteredRingGrading.ConvexMeasureShiftNs (V B γ) (V' B γ) := matrix_linear_ne_zero_lem_712 B hγ
  set Y := zmodDef_6 p N y s with h_step_hyp_54166
  set u := zmodZmodDef_230 N ω s
  set δ := zmodZmodDef_106 N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨h_le_hyp_1588, h_log_height_hyp_42, h_step_hyp_15554, h_step_hyp_51820⟩ := ConvexMeasureNs1284.convex_measure_eq_zero_of_zmod_lem_28 B hγ hy s u
  obtain ⟨t, ht⟩ := ConvexMeasureNs1284.polynomial_rings_exists_lem_8 hγ u
  obtain ⟨h_det_lt_hyp_4, h_le_hyp_6784, -, -⟩ := ConvexMeasureNs1284.convex_measure_eq_zero_of_zmod_lem_28 B hγ hy s t
  have h_le_hyp_12244 : tensorLiouvilleDef_126 Y (convex_measure_eq_lem_6218 B γ u) = 0 := ConvexMeasureNs1284.convex_measure_eq_zero_lem_98 B hγ ht h_le_hyp_1588 h_log_height_hyp_42 h_det_lt_hyp_4 h_le_hyp_6784
  obtain ⟨h_step_hyp_53104, h_step_hyp_21950⟩ := ConvexMeasureNs1284.convex_measure_eq_zero_lem_288 B hγ u
  have h_step_hyp_28770 : CoreArithmeticNs3666.ConvexMeasureNs1122 (V B γ) (V' B γ) (δ • convex_measure_eq_lem_6218 B γ u ⊞₂ Y) :=
    ConvexMeasureNs1284.convex_measure_prop_lem_1626 hV (ConvexMeasureNs1284.matrix_linear_prop_lem_2034 (matrix_linear_prop_lem_1964 B hγ hγ u).1 _) (convex_measure_prop_lem_1720 N s hV fun v core_arithmetic_eq_lem_15176 => MatrixLinearProductsNs.matrix_linear_prop_lem_1964 hγ (hy v core_arithmetic_eq_lem_15176))
  have hWV : tensorLiouvilleDef_126 (δ • convex_measure_eq_lem_6218 B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := convex_measure_le_lem_3684 (V B γ) (δ • convex_measure_eq_lem_6218 B γ u) Y
    have h2 := convex_measure_le_lem_3684 (V' B γ) (δ • convex_measure_eq_lem_6218 B γ u) Y
    rw [convex_measure_eq_lem_500 (V B γ) (δ • convex_measure_eq_lem_6218 B γ u), convex_measure_eq_lem_500 (V B γ) Y, convex_measure_eq_lem_500 (V B γ) (_ ⊞₂ _), convex_measure_eq_lem_1146, h_step_hyp_53104, h_step_hyp_15554] at h1
    rw [convex_measure_eq_lem_500 (V' B γ) (δ • convex_measure_eq_lem_6218 B γ u), convex_measure_eq_lem_500 (V' B γ) Y, convex_measure_eq_lem_500 (V' B γ) (_ ⊞₂ _), convex_measure_eq_lem_1146, h_step_hyp_21950, h_step_hyp_51820] at h2
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h_step_hyp_28770
    linarith
  have coeff_ne_zero_of_val_lem : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_exp_le_hyp_62 : norm_integral_eq_of_measurable_lem (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(matrix_linear_eq_zero_lem_1516 B hγ coeff_ne_zero_of_val_lem).1, convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, integral_eq_lem_74 B hγ hγ, integral_eq_lem_74 B hγ hγ,
      integral_eq_lem_74 B hγ hγ, if_pos rfl, if_pos rfl, if_neg coeff_ne_zero_of_val_lem]
    ring
  have h_finrank_le_hyp_46 : norm_integral_eq_of_measurable_lem (convex_measure_eq_lem_6218 B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => norm_integral_eq_of_measurable_lem x ^ 2) (matrix_linear_eq_lem_5148 B hγ u).1
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, h_step_hyp_53104, ← convex_measure_eq_zero_lem_266 (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u), integral_eq_lem_74 B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, h_exp_le_hyp_62] at h
    push_cast at h
    linarith
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hWV, convex_measure_eq_lem_1146, convex_measure_eq_lem_500 (convex_measure_eq_lem_6218 B γ u) Y, h_le_hyp_12244,
    mul_pow, mul_pow, h_exp_le_hyp_62, h_finrank_le_hyp_46, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem sum_mem_lem_248 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    ConvexMeasureNs1140 p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ConvexMeasureNs1140.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem sum_eq_zero_lem_6 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem zmod_eq_zero_lem_82 : V B 0 = 0 := by
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : ConvexMeasureNs1140 p (0 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 0
  rw [(matrix_linear_eq_zero_lem_1516 B h0 matrix_linear_le_lem_662).1]
  have hz : ∀ t, B.F 0 (absZmodDef_34 t) = 0 := fun t => abs_eq_zero_lem_248 B h0 (matrix_linear_ne_zero_of_zmod_lem_20 t) (fun _ _ => rfl)
  show B.F 0 (absZmodDef_34 _) ⊞₂ B.F 0 (absZmodDef_34 _) = 0
  rw [hz, hz, convex_measure_eq_lem_2852]

theorem convex_measure_eq_zero_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    contSumZmodDef N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [contSumZmodDef, convex_measure_eq_zero_of_zmod_lem_42]

theorem sum_mem_of_zmod_lem_22 {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, contSumZmodDef N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (matrix_linear_prop_of_mvpoly_poly_lem_16 B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (absZmodDef_34 v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : ConvexMeasureNs1140 p (0 : ℝ → ℝ≥0) := ConvexMeasureNs1140.const 0
      rw [abs_eq_zero_lem_248 B h0 (matrix_linear_ne_zero_of_zmod_lem_20 v) (fun _ _ => rfl), zmod_eq_zero_lem_82, convex_measure_eq_lem_2852, convex_measure_eq_lem_5090,
        convex_measure_eq_lem_2852]
    rw [convex_measure_eq_lem_7684 N s e]
    simp only [convex_measure_eq_zero_of_zmod_lem, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h_sum_hyp_320 : ∀ v, ConvexMeasureNs1140 p (∑ j ∈ S, a v j • γ j) := fun v => sum_mem_lem_248 γ hγ (a v) S
    have h_nat_deg_hyp_62 : ∀ v, ConvexMeasureNs1140 p (∑ j ∈ S, b v j • γ j) := fun v => sum_mem_lem_248 γ hγ (b v) S
    have e1 : zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        zmodDef_6 p N (fun v => (a v i • matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((matrix_linear_prop_of_mvpoly_poly_lem_16 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      convex_measure_eq_lem_7684 N s fun v core_arithmetic_eq_lem_15176 => IsMvpolyPolyEqPred34 B (hγ i) (hγ i) (h_sum_hyp_320 v) (h_nat_deg_hyp_62 v) _ _ (hy v core_arithmetic_eq_lem_15176) v
    have hy' : ∀ v ∈ N, MatrixLinearProductsNs B (γ i) ((matrix_linear_prop_of_mvpoly_poly_lem_16 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v core_arithmetic_eq_lem_15176 => convex_measure_prop_of_zmod_lem_92 B (hγ i) (h_sum_hyp_320 v) (h_nat_deg_hyp_62 v) (sum_eq_zero_lem_6 γ hdisj (a v) hi)
        (sum_eq_zero_lem_6 γ hdisj (b v) hi) (hy v core_arithmetic_eq_lem_15176) v
    have h2 := sum_integral_mem_of_zmod_lem B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have matrix_linear_eq_lem_9940 : ∫ μ, contSumZmodDef N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (zmodZmodDef_106 N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, contSumZmodDef N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((integrable_abs_integral_eq_lem (hγ i) (hγ i) B.convex_measure_eq_zero_lem_168).const_mul _)
        (integrable_prop_of_zmod_lem B N h_sum_hyp_320 h_nat_deg_hyp_62)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        sum_mem_of_zmod_lem_24 N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => sum_eq_zero_lem_6 γ hdisj (a v) hi μ) (fun v μ => sum_eq_zero_lem_6 γ hdisj (b v) hi μ) μ)
    rw [matrix_linear_eq_lem_9940]
    ring

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
