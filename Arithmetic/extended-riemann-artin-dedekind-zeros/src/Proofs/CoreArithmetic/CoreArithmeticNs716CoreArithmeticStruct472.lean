module

public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716

open ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

abbrev CoreArithmeticStruct472 (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def coreArithmeticDef_552 {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ → ℤ → ℕ :=
  Sum.elim (coreArithmeticDef_914 f) (fun i => convexMeasureDef_848 m f i.1)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716
