module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart14
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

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

theorem sum_mem_of_zmod_lem_6 {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, MatrixLinearProductsNs B γ (y v)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => (ω v • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ β v • ConvexMeasureFrameNs.V B γ) ⊞₂ y v) s =
      (zmodZmodDef_106 N ω • convex_measure_eq_lem_6218 B γ (zmodZmodDef_230 N ω s) ⊞₂ zmodDef_6 p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • ConvexMeasureFrameNs.V B γ := by
  have hV : FilteredRingGrading.ConvexMeasureShiftNs (V B γ) (V' B γ) := matrix_linear_ne_zero_lem_712 B hγ
  have h_step_hyp_4362 : ∀ (a : ℝ≥0) u, CoreArithmeticNs3666.ConvexMeasureNs1122 (V B γ) (V' B γ) (a • convex_measure_eq_lem_6218 B γ u) := fun a u =>
    matrix_linear_prop_lem_2034 (matrix_linear_prop_lem_1964 B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ β v • ConvexMeasureFrameNs.V B γ) ⊞₂ y v =
      (ω v • convex_measure_eq_lem_6218 B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • ConvexMeasureFrameNs.V B γ := by
    intro v core_arithmetic_eq_lem_15176
    rw [← (matrix_linear_eq_lem_5148 B hγ v).1, convex_measure_eq_lem_5054, smul_smul, CoreArithmeticNs2318.core_arithmetic_eq_lem_19598]
    exact matrix_linear_eq_lem_1116 hV (h_step_hyp_4362 _ v) (MatrixLinearProductsNs.matrix_linear_prop_lem_1964 hγ (hy v core_arithmetic_eq_lem_15176)) _
  rw [convex_measure_eq_lem_7684 N s hA,
    sum_mem_of_zmod_lem hV (fun v core_arithmetic_eq_lem_15176 => convex_measure_prop_lem_1626 hV (h_step_hyp_4362 _ v) (MatrixLinearProductsNs.matrix_linear_prop_lem_1964 hγ (hy v core_arithmetic_eq_lem_15176)))]
  congr 1
  unfold zmodDef_6
  have h := convex_measure_eq_of_zmod_lem_234 p (convex_measure_eq_lem_1214 B) (matrix_linear_eq_lem_12798 (B := B) hγ hI) N
    (fun u => y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) (fun v core_arithmetic_eq_lem_15176 => by simpa using MatrixLinearProductsNs.zmod_eq_lem_1176 hγ (hy v core_arithmetic_eq_lem_15176)) ω
    (fun u => ω (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) (fun v _ => by simp) s
  simpa using h

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
