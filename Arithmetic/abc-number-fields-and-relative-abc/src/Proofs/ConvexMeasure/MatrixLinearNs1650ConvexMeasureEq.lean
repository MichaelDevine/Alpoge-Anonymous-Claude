module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCell
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart21
import Proofs.CoreArithmetic.MatrixLinearNs2822LimitsCoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.ConvexMeasureNs2026
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M} {y : M.F}

def IsConvexMeasureEqZeroPred22 (N : ConvexMeasureCellNs8 M) (y : M.F) (s : OnePoint (AlgClosureLoc6 p)) : M.F := convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 N.up y N.deriv_norm_integral_le_lem_2) s

variable (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) (fix : IsConvexMeasureEqZeroPred22 N y (1 : AlgClosureLoc6 p) = y)
include matrix_linear_eq_zero_lem_912 fix

theorem convex_measure_eq_lem_1400 (j i : ℕ) :
    HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.convex_measure_eq_lem_7204 (Fact.out : p.Prime).ne_zero j
  have compl := fun a => ConvexMeasureNs826.convex_measure_eq_lem_2758 N.matrix_linear_eq_lem_3368 (matrix_linear_eq_zero_lem_912 a)
  have schemes_curves_lt_lem_130 : ∀ l : ℤ, G.core_arithmetic_le_lem_36 l = N.deriv_norm_integral_le_lem_2.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ((lt l).trans_le (iSup₂_le fun b hb => N.deriv_norm_integral_le_lem_2.anti (le_of_lt hb))) ?_
    linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (compl (l / (p : ℝ) ^ j)), ConvexMeasureNs826.tendsto_eventually_lem_20 (ge l ▸ G.convex_measure_prop_lem_14 l)]
  let S : MatrixLinearNs344.ConvexMeasureNs860 M := ⟨N.up, N.deriv_norm_integral_le_lem_2, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [schemes_curves_lt_lem_130, mul_one_div]⟩
  have fixed : ∀ e, S.ArtinGaloisNs22 (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := MatrixLinearNs2822.core_arithmetic_le_lem_5078 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.deriv_norm_integral_le_lem_2)
      (1 : AlgClosureLoc6 p)
    rwa [MatrixLinearNs2822.core_arithmetic_eq_lem_2844, MatrixLinearNs2822.core_arithmetic_eq_lem_9350, one_pow, show convexMeasureDef_844 p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.convex_measure_eq_lem_1400 p rfl matrix_linear_eq_zero_lem_912 (v := (1, 1)) (by simp) fixed i β

private theorem core_arithmetic_prop_of_prime_lem_38 (D : ℕ) {t : (AlgClosureLoc6 p)ˣ} (ht : t ≠ 1) :
    MatrixLinearExpansionNs ((p : ℝ≥0) ^ D • IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)) (convexMeasureDef_274 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.convex_measure_eq_lem_7204 hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).convex_measure_prop_lem 1 0 one_pos
  have h_step_hyp_15600 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, MatrixLinearNs344.CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) n)) := fun n l => by
    simp only [h_step_hyp_15600, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact convex_measure_eq_lem_1400 matrix_linear_eq_zero_lem_912 fix D n _
  have fib : convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (MatrixLinearNs2822.convex_measure_le_lem_54 G) b (MatrixLinearNs2822.matrixLinearDef_832 G)) (t : AlgClosureLoc6 p) = convexMeasureDef_570 (N.tor p D t)⁻¹ b :=
    MatrixLinearNs2822.core_arithmetic_eq_lem_23274 G (fun a => by rw [h_step_hyp_15600, h_step_hyp_15600, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.convex_measure_eq_lem_6262, fn, Units.val_inv_eq_inv_val])
  rw [IsConvexMeasureEqZeroPred22, ← MatrixLinearNs2822.core_arithmetic_eq_lem_9350]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (MatrixLinearNs2822.core_arithmetic_le_lem_2666 (a' := MatrixLinearNs2822.convex_measure_le_lem_54 G) (b' := b) (c' := MatrixLinearNs2822.matrixLinearDef_832 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, MatrixLinearNs2822.matrix_linear_eq_lem_9934, ge]
      exact anti _ (ceil r)
    · rw [step, h_step_hyp_15600]
      exact anti _ (ceil r)
    · rw [step, MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, convex_measure_eq_lem_3418, convex_measure_eq_lem_5926, h_step_hyp_15600, step]
      exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((MatrixLinearNs2822.core_arithmetic_le_lem_2666 (a := MatrixLinearNs2822.convex_measure_le_lem_54 G) (b := b) (c := MatrixLinearNs2822.matrixLinearDef_832 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (FilteredRingGrading.anti _ (by linarith)))
    · rw [fib, convex_measure_eq_lem_3418, convex_measure_eq_lem_5926, h_step_hyp_15600, step]
      exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (anti _ (ceil a))
    · rw [step, MatrixLinearNs2822.matrix_linear_eq_lem_9934, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, h_step_hyp_15600, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, lt]
      refine iSup₂_le fun c hc => N.deriv_norm_integral_le_lem_2.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem convex_measure_prop_lem_1634 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    MatrixLinearExpansionNs (IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)) (convexMeasureDef_274 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := core_arithmetic_prop_of_prime_lem_38 matrix_linear_eq_zero_lem_912 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [convex_measure_eq_lem_5926, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, up] at this
    exact this.trans (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [convex_measure_eq_lem_5926, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, FilteredRingGrading.convex_measure_eq_lem_7182 hΛ, up] at this
    exact this.trans (FilteredRingGrading.anti _ (down a))

end PlacedTensorLiouville.MatrixLinearNs1650
