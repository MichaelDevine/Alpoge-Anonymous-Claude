module
public import Proofs.MatrixLinear.AbelianHeightsPrimeBijEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open KaehlerDifferential

private def artinGaloisDef_1164 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma artin_galois_prop_lem_744 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (artinGaloisDef_1164 (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma artin_galois_prop_lem_1496 {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (artinGaloisDef_1164 (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem artin_galois_eq_lem_3364 : IsMatrixLinearEqPred620 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (artinGaloisDef_1164 x)
    (artin_galois_prop_lem_1496 hB.1) (artin_galois_prop_lem_744 x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (artinGaloisDef_1164 x) hE.1 hE.2

end Arithmetic2.AbelianHeights
