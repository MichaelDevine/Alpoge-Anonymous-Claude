module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart47
import Proofs.MatrixLinear.MatrixLinearNs2822LimitsCoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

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
    HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, matrix_eq_lem_224, IsSumExistsPred28, hlt⟩ := N.convex_measure_eq_lem_7204 (Fact.out : p.Prime).ne_zero j
  let S : MatrixLinearNs344.ConvexMeasureNs860 M := ⟨N.up, N.deriv_norm_integral_le_lem_2, y, G, 1 / (p : ℝ) ^ j,
    fun a => ConvexMeasureNs826.convex_measure_eq_lem_2758 N.matrix_linear_eq_lem_3368 (matrix_linear_eq_zero_lem_912 a), fun i => by rw [IsSumExistsPred28 i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.deriv_norm_integral_le_lem_2.step b) :=
        N.matrix_linear_eq_lem_3368.convex_measure_mem_lem_280 _
      refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup₂_le fun b hb => N.deriv_norm_integral_le_lem_2.anti hb.le) ?_
      linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 c,
        ConvexMeasureNs826.tendsto_eventually_lem_20 (ConvexMeasureNs826.convex_measure_eq_lem_2758 N.matrix_linear_eq_lem_3368 (matrix_linear_eq_zero_lem_912 (i / (p : ℝ) ^ j)))]⟩
  rw [IsConvexMeasureEqZeroPred22] at fix
  intro β
  have h : (y.step β).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.convex_measure_eq_lem_1400 p rfl matrix_linear_eq_zero_lem_912 (v := (1, 1)) (by simp) (fun e T => by
      have := MatrixLinearNs2822.core_arithmetic_le_lem_5078 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.deriv_norm_integral_le_lem_2) (1 : AlgClosureLoc6 p)
      rwa [MatrixLinearNs2822.core_arithmetic_eq_lem_9350, one_pow, fix, MatrixLinearNs2822.core_arithmetic_eq_lem_2844 T] at this) i β
  rwa [matrix_eq_lem_224, mul_one_div] at h
private theorem core_arithmetic_prop_of_prime_lem_38 (D : ℕ) {t : (AlgClosureLoc6 p)ˣ} (ht : t ≠ 1) :
    MatrixLinearExpansionNs ((p : ℝ≥0) ^ D • IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p))
      (convexMeasureDef_274 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_eq_hyp_4494 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_matrix_hyp_36 : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, matrix_eq_lem_224, IsSumExistsPred28, hlt⟩ := N.convex_measure_eq_lem_7204 hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).convex_measure_prop_lem 1 0 one_pos, fun a => by simp⟩
  have fib := MatrixLinearNs2822.core_arithmetic_eq_lem_23274 G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [matrix_eq_lem_224, hb, Int.ceil_intCast, FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, h_matrix_hyp_36]
      exact (convex_measure_eq_lem_1400 matrix_linear_eq_zero_lem_912 fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, matrix_eq_lem_224]; simp)
  rw [IsConvexMeasureEqZeroPred22, ← MatrixLinearNs2822.core_arithmetic_eq_lem_9350]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [convex_measure_eq_lem_5926]
  · refine (MatrixLinearNs2822.core_arithmetic_le_lem_2666 (a' := MatrixLinearNs2822.convex_measure_le_lem_54 G) (b' := b) (c' := MatrixLinearNs2822.matrixLinearDef_832 G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, MatrixLinearNs2822.matrix_linear_eq_lem_9934, IsSumExistsPred28, h_matrix_hyp_36]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact FilteredRingGrading.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, hlt, sub_zero, h_matrix_hyp_36]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, convex_measure_eq_lem_3418, hb]
      exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (FilteredRingGrading.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((MatrixLinearNs2822.core_arithmetic_le_lem_2666 (a := MatrixLinearNs2822.convex_measure_le_lem_54 G) (b := b)
      (c := MatrixLinearNs2822.matrixLinearDef_832 G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (FilteredRingGrading.anti _ (by linarith)))
    · rw [fib, convex_measure_eq_lem_3418, hb]
      exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (FilteredRingGrading.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, MatrixLinearNs2822.matrix_linear_eq_lem_9934, IsSumExistsPred28, h_matrix_hyp_36, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact FilteredRingGrading.anti _ (Int.le_ceil r)
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, hlt, h_matrix_hyp_36]
      exact iSup₂_le fun c hc => N.deriv_norm_integral_le_lem_2.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem convex_measure_prop_lem_1634 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    MatrixLinearExpansionNs (IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)) (convexMeasureDef_274 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 y (by positivity)
  have h_eq_hyp_4494 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := core_arithmetic_prop_of_prime_lem_38 matrix_linear_eq_zero_lem_912 fix D ht
  refine MatrixLinearExpansionNs.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [convex_measure_eq_lem_5926, FilteredRingGrading.convex_measure_eq_lem_7182 h_eq_hyp_4494, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end PlacedTensorLiouville.MatrixLinearNs1650
