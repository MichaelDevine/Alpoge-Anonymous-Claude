import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace aux_sym_5167.AuxNs5216.AuxNs2168

theorem intermediate_field_lem_9 {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    (hk : (⊤ : IntermediateField ℚ k).FG) (hF : (⊤ : IntermediateField k F).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk hF ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem exists_of_intermediate_field_lem_7 {F : Type} [Field F] [CharZero F]
    (hF : (⊤ : IntermediateField ℚ F).FG) :
    ∃ (r : ℕ) (t : Fin r → F), IsTranscendenceBasis ℚ t := by
  obtain ⟨s, hs⟩ := hF
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set F)
  have := (s.finite_toSet.subset aux_sym_1270).fintype
  exact ⟨Fintype.card t, _, ht.comp_equiv (Fintype.equivFin t).symm⟩

theorem aux_lem_146 {F : Type} [Field F] [CharZero F] {r : ℕ} {t : Fin r → F}
    (ht : IsTranscendenceBasis ℚ t) (a : F) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) a :=
  ht.isAlgebraic_field.isAlgebraic a

end aux_sym_5167.AuxNs5216.AuxNs2168
