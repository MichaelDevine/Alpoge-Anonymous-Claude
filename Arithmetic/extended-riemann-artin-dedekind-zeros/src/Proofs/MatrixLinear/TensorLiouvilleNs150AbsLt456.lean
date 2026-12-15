module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMvpolyPolyAbsPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs150
universe u
open CoreArithmeticNs170
variable {R : Type} [CommRing R] {I : Type} {M : I → CoreArithmeticNs170.{u} R} {ι : Type} [Fintype ι]

theorem abs_lt_lem_456 (S : ∀ i, (M i).Sub Unit) : IsSubmoduleIffPred52 (fun i => (S i).pow ι) = (IsSubmoduleIffPred52 S).pow ι := by
  apply Subtype.ext
  ext x
  rw [submodule_iff_lem_84]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact submodule_iff_lem_84.2 fun i => h i j
  · intro h i j
    exact submodule_iff_lem_84.1 (h j) i

end PlacedTensorLiouville.TensorLiouvilleNs150
