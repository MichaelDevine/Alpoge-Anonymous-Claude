module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
import Proofs.TensorLiouville.TensorLiouvilleNs48ToF

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Γ : Type} [Group Γ]

theorem sum_zmod_exists_lem_6 (a : ConvexMeasureNs1594 Γ M) (V : M.F) (h : ∀ g, a.convexMeasureDef_370 g V = V) :
    ∃ (N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (V' : N.F) (b : ConvexMeasureNs1594 Γ N), ConvexMeasureNs826.TensorLiouvilleNs98 d V V' ∧
      (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.matrixLinearDef_1292 ι S) = d.matrixLinearDef_1292 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        tensorLiouvilleDef_126 V (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 V (z v) → d.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, matrixLinearDef_1292, zmod_eq_lem_226, fix, -⟩ := M.tensor_liouville_exists_lem_80 V (TensorLiouvilleNs48.toF a) h
  exact ⟨N, _, V', TensorLiouvilleNs48.primeSumZmodDef_2 b, matrixLinearDef_1292, fix, fun g ι _ S => (zmod_eq_lem_226 g ι S).symm, fun C z s hz =>
    TensorLiouvilleNs48.tensor_liouville_eq_of_sum_lem_4 C z s D U hD hz⟩
theorem sum_zmod_exists_lem_2 (V : M.F) :
    ∃ (N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (V' : N.F), ConvexMeasureNs826.TensorLiouvilleNs98 d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        tensorLiouvilleDef_126 V (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 V (z v) → d.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (z v)) s := by
  obtain ⟨N, d, V', -, matrixLinearDef_1292, -, -, bot⟩ := sum_zmod_exists_lem_6 (TensorLiouvilleNs48.primeSumZmodDef_2 (ConvexMeasureNs826.ConvexMeasureNs1594.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', matrixLinearDef_1292, bot⟩

end PlacedTensorLiouville.MatrixLinearNs370
