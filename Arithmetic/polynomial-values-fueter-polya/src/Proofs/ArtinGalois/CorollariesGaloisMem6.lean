module
public import Proofs.AbelianHeights.CorollariesAbsZmodPred12

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem galois_mem_lem_6 (F : Type) [Field F] [NumberField F]
    (S : Finset (AlgebraicClosure F)) :
    ∃ L : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F L ∧ IsGalois F L ∧ ∀ x ∈ S, x ∈ L := by
  let M := FiniteGaloisIntermediateField.adjoin F (S : Set (AlgebraicClosure F))
  exact ⟨M.toIntermediateField, M.finiteDimensional, M.isGalois,
    fun x hx => FiniteGaloisIntermediateField.subset_adjoin F (S : Set (AlgebraicClosure F)) hx⟩

end Corollaries
