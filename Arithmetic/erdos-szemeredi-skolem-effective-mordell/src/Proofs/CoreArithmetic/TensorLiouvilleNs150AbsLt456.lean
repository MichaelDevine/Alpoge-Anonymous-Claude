module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMvpolyPolyAbs

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs150
universe u
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {I : Type} {M : I → CoreArithmeticNs170.{u} R} {ι : Type} [Fintype ι]

theorem abs_lt_lem_456 (S : ∀ i, (M i).Sub Unit) : IsSubmoduleIffPred52 (fun i => (S i).pow ι) = (IsSubmoduleIffPred52 S).pow ι :=
  Sub.ext fun _ => submodule_iff_lem_84.trans <| (forall_congr' fun _ => Sub.submodule_iff_lem_6).trans <| forall_comm.trans <|
    (Sub.submodule_iff_lem_6.trans (forall_congr' fun _ => submodule_iff_lem_84)).symm

end PlacedTensorLiouville.TensorLiouvilleNs150
