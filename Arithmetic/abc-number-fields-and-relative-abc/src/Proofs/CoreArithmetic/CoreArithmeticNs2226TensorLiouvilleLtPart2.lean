import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs606Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs606
variable {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem IsTensorLiouvilleLtPred (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} (hs : ∀ v, s ≠ N v) : C.E.MatrixLinearNs2764 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, C.E.cast v, C.submoduleZmodDef_2 v, matrixMatrixDef_262, CoreArithmeticNs1622.coreArithmeticDef_22, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} (hs : ∀ v, s ≠ N v) : A.ConvexMeasureReductionNs2 (C.convex_measure_eq_lem_120 s) := by
  have hp := IsTensorLiouvilleLtPred C hs
  rw [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, ← C.E.convex_measure_ne_zero_lem_170 hp]
  refine ⟨(C.E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, C.E.matrix_linear_eq_lem_7538 _ hp.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (C.E.matrix_linear_prop_lem_1748 (fun v => (C.E.fin v).2) _ _).1

theorem abs_lt_lem_104 (C : A.CoreArithmeticNs2430 k R H N z) {s : A.CoreArithmeticNs16} (hs : ∀ v, s ≠ N v) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (C.convex_measure_eq_lem_120 s) (k * R) := by
  have hp := IsTensorLiouvilleLtPred C hs
  have hR : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  rw [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, ← C.E.convex_measure_ne_zero_lem_170 hp, ← hR]
  exact C.E.convex_measure_eq_lem_882 hp.1

end CoreArithmeticNs606

theorem core_arithmetic_eq_lem_23676 : CoreArithmeticNs606 := fun _ _ _ _ _ _ C _ hs =>
    ⟨CoreArithmeticNs606.fin C hs, CoreArithmeticNs606.abs_lt_lem_104 C hs⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
