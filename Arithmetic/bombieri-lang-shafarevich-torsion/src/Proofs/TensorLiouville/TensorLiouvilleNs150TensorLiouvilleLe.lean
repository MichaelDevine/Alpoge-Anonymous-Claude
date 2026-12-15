module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart2

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs150
universe u
open ConvexMeasureNs826
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → ConvexMeasureNs826.{u} R} {N N' : ConvexMeasureNs826.{u} R}
  (U : TensorLiouvilleNs12 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tensor_liouville_le_lem_86 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.IsSubmoduleIffPred S ≤ U.IsSubmoduleIffPred T) :
    U'.IsSubmoduleIffPred (fun i => (φ i).app ι (S i)) ≤ U'.IsSubmoduleIffPred fun i => (φ i).app ι (T i) :=
  (U'.tensorLiouvilleDef_124 ι).tendsto_iff_lem_10.2 <| ((U.tensorLiouvilleDef_124 ι).tendsto_iff_lem_10.1 l).congr' <|
    h.mono fun i hi => (hi.convex_measure_eq_lem_4764 (S i) (T i)).symm

theorem tensor_liouville_eq_lem_712 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.IsSubmoduleIffPred S = U.IsSubmoduleIffPred T) :
    U'.IsSubmoduleIffPred (fun i => (φ i).app ι (S i)) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (T i) :=
  le_antisymm (tensor_liouville_le_lem_86 U U' h e.le) (tensor_liouville_le_lem_86 U U' h e.ge)

end PlacedTensorLiouville.TensorLiouvilleNs150
