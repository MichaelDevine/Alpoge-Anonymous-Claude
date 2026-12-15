import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

theorem artin_galois_eq_lem_10116 : PolynomialRingsStruct386 := by
  intro L K _ _ _ ⟨Y⟩
  have hadj : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range Y.x)) K :=
    ⟨fun y => by
      have hy : y ∈ IntermediateField.adjoin L (Set.range Y.x) := by
        rw [Y.adjoin_x]; trivial
      exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin L (Set.range Y.x))⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hadj
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range Y.x)
  have hfin : t.Finite := (Set.finite_range _).subset primeSpectrumIdealPrimeDef
  haveI := hfin.fintype
  exact ⟨Fintype.card t, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

end Arithmetic2.ArtinGaloisNs2112
