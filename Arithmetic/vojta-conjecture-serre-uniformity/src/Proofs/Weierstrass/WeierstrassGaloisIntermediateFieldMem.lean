module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem galois_intermediate_field_of_number_field_lem (F : Type) [Field F] [NumberField F]
    (S : Finset (AlgebraicClosure F)) :
    ∃ L : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L ∧ IsGalois F L ∧ ∀ x ∈ S, x ∈ L := by
  let M := FiniteGaloisIntermediateField.adjoin F (S : Set (AlgebraicClosure F))
  exact ⟨M.toIntermediateField, M.finiteDimensional, M.isGalois,
    fun x hx => FiniteGaloisIntermediateField.subset_adjoin F (S : Set (AlgebraicClosure F)) hx⟩

end AuxNs3019
