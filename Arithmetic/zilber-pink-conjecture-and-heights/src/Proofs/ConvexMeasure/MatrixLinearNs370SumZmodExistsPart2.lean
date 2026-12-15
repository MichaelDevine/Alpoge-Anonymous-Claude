module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

import Proofs.TensorLiouville.TensorLiouvilleNs48ToFPart2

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
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.matrixLinearDef_1292 ι S) = d.matrixLinearDef_1292 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        tensorLiouvilleDef_126 V (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 V (z v) →
          d.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_80 M V (TensorLiouvilleNs48.toF a) h
  ⟨N, _, V', TensorLiouvilleNs48.primeSumZmodDef_2 b, H.2.1, H.2.2.2.1, fun g ι _ S => (H.2.2.1 g ι S).symm,
    fun C z s hs =>
    tensor_liouville_eq_of_sum_lem_12 p _ _ _ D U hD (TensorLiouvilleNs48.sum_mem_lem_564 C z (tensorLiouvilleDef_126 V) ▸ hs)⟩

theorem sum_zmod_exists_lem_2 (V : M.F) :
    ∃ (N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (V' : N.F), ConvexMeasureNs826.TensorLiouvilleNs98 d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        tensorLiouvilleDef_126 V (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 V (z v) →
          d.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    sum_zmod_exists_lem_6 (TensorLiouvilleNs48.primeSumZmodDef_2 (ConvexMeasureNs826.ConvexMeasureNs1594.triv Unit _)) V fun _ => rfl
  ⟨N, d, V', h.1, h.2.2.2⟩

end PlacedTensorLiouville.MatrixLinearNs370
