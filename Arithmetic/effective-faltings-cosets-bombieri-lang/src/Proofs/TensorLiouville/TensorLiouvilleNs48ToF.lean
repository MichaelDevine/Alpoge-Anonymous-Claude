module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
public import Proofs.TensorLiouville.MatrixLinearNs370UltraSumLe942
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
open CoreArithmeticNs3666 CoreArithmeticNs176

section ConvexMeasureNs1594
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Γ : Type} [Group Γ]
def toF (a : ConvexMeasureNs1594 Γ M) : ConvexMeasureNs826.ConvexMeasureNs1594 Γ M := ⟨a.toConvexMeasureNs1594, a.matrixLinearDef_900⟩
def primeSumZmodDef_2 (a : ConvexMeasureNs826.ConvexMeasureNs1594 Γ M) : ConvexMeasureNs1594 Γ M := ⟨a.toConvexMeasureNs1594, a.matrixLinearDef_900⟩
end ConvexMeasureNs1594

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_mem_lem_564 (f : M.F → ℝ) :
    ∑ v ∈ C.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), f (z (Function.invFun (linear_recurrence_le_lem p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective _]

theorem tensor_liouville_eq_of_sum_lem_4 {I : Type} {𝒰 : Ultrafilter I} (D : I → M.ConvexMeasureClassesNs) {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}
    (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 (fun i => (D i).matrixLinearDef_1292) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : tensorLiouvilleDef_126 V (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 V (z v)) :
    (U.core_arithmetic_le_of_poly_lem_2 fun i => (D i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 (zmodDef_6 p C z s) =
      zmodDef_6 p C (fun v => (U.core_arithmetic_le_of_poly_lem_2 fun i => (D i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 (z v)) s :=
  tensor_liouville_eq_of_sum_lem_12 p _ _ _ D U hD (h.trans_eq (sum_mem_lem_564 C z (tensorLiouvilleDef_126 V)).symm)

theorem tensor_liouville_eq_lem_520 {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}
    (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 P N) (d : ∀ i, ConvexMeasureNs826.ConvexMeasureNs2184 M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => (d i).convexMeasureDef_370 (z v)) s) :
    (U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => (U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 (z v)) s := by
  simp only [U.tensor_liouville_eq_lem_750]
  refine ((U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 h).trans (tensor_liouville_eq_lem_836 p _ _ U (fun i => (d i).mass_2.le)
    (fun v i => (d i).convexMeasureDef_370 (z (Function.invFun (linear_recurrence_le_lem p) v))) fun v _ => ConvexMeasureNs826.TensorLiouvilleNs12.tensor_liouville_eq_lem_962 _ _).symm

end PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
