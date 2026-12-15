module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs796SubmoduleAbsMemPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1168

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem convex_measure_eq_lem_5624 (D : ℕ) (s : (AlgClosureLoc6 p)ˣ) : (X.core_arithmetic_le_lem_114 0).tor p D s = 1 := by
  apply Units.ext
  rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262, Units.val_one]
  unfold MatrixLinearNs850.core_arithmetic_le_lem_114
  rw [convex_measure_eq_lem_5126 (X.matrix_linear_eq_lem_7132 0) ((ConvexMeasureNs796.convex_measure_ne_zero_lem_20 p D).map fun i => (s : AlgClosureLoc6 p) ^ i)]
  have hf : ((fun a => (s : AlgClosureLoc6 p) ^ convexMeasureDef_80 p D a) ∘ matrix_linear_prop_of_mvpoly_poly_lem_16 0) = 1 := by
    funext x
    have hl : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 0 x = 0 := by
      unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
      exact Finsupp.sum_zero_index
    have h_step_hyp_17160 : PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_80 p D 0 = 0 := by
      unfold PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_80
      simp
    simp only [Function.comp_apply, hl, h_step_hyp_17160, Pi.one_apply, zpow_zero]
  rw [hf, convex_measure_eq_lem_1424]

theorem convex_measure_eq_lem_4476 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i)) • y D i := by
  have h_step_hyp_57348 : ∀ k' : ℕ →₀ ℤ, ∀ D i, (X.core_arithmetic_le_lem_114 k').ConvexMeasureCellNs6 (((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i))⁻¹).1 := fun k' D i => by
    have hc : (X.core_arithmetic_le_lem_114 k').ConvexMeasureCellNs6 ((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i)).1 := by
      rw [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
      exact X.matrix_linear_eq_lem_7750 k' (-k) _
    exact hc.core_arithmetic_eq_lem_90
  have matrix_linear_eq_lem_8390 := h.tensor_liouville_prop_lem_2 (u := fun D i => ((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i))⁻¹) (h_step_hyp_57348 k)
  have hzk' := (MatrixLinearNs850.matrix_linear_eq_lem_7660 h).tensor_liouville_prop_lem_2 (u := fun D i => ((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i))⁻¹) (h_step_hyp_57348 (-k))
  have S := MatrixLinearNs850.matrix_linear_eq_lem_13180 matrix_linear_eq_lem_8390 hzk' t
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans (S.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))
  · rw [add_neg_cancel, convex_measure_eq_lem_5624 X D (t i), map_one, one_smul]
  · rw [← mul_smul, ← map_mul, mul_inv_cancel_right]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1168
