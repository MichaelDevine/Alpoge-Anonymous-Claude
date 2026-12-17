module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly65

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open IntermediateField

namespace AuxNs3721
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem intermediate_field_lem_17 (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem aux_eq_lem_9701 (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end AuxNs3721

open AuxNs3721 in
theorem aux_sym_1227 : AuxNs3721 := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨intermediate_field_lem_17 t, aux_eq_lem_9701 t ht, fun x hx => hclosed x hx⟩

end aux_sym_5167.aux_sym_9420
