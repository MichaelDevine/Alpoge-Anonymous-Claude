module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs150
universe u
open ConvexMeasureNs826
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → ConvexMeasureNs826.{u} R}
  {N N' : ConvexMeasureNs826.{u} R}
  (U : TensorLiouvilleNs12 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem tensor_liouville_eq_lem_340 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) (S : ∀ i, (M i).Sub ι) :
    matrixLinearDef_900 (U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i)) = matrixLinearDef_900 (U.IsSubmoduleIffPred S) := by
  rw [U'.surj_eq_lem_26, U.surj_eq_lem_26]
  exact tensor_liouville_eq_lem_56 (h.mono fun i hi => hi ι (S i))

theorem tensor_liouville_le_lem_86 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.IsSubmoduleIffPred S ≤ U.IsSubmoduleIffPred T) :
    U'.IsSubmoduleIffPred (fun i => (φ i).app ι (S i)) ≤ U'.IsSubmoduleIffPred fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (tendsto_mono_exists_lem_2 hlt).ne ?_
  rw [← U'.convex_measure_eq_lem_2728, tensor_liouville_eq_lem_340 U U' h, ← inf_eq_left.2 l, ← U.convex_measure_eq_lem_2728, ← tensor_liouville_eq_lem_340 U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem tensor_liouville_eq_lem_712 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.IsSubmoduleIffPred S = U.IsSubmoduleIffPred T) :
    U'.IsSubmoduleIffPred (fun i => (φ i).app ι (S i)) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (T i) :=
  le_antisymm (tensor_liouville_le_lem_86 U U' h e.le) (tensor_liouville_le_lem_86 U U' h e.ge)

end PlacedTensorLiouville.TensorLiouvilleNs150
