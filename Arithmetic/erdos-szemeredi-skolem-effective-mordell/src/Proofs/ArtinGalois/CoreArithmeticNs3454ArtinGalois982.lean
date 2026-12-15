module
public import Proofs.ArtinGalois.CoreArithmeticNs3454PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open IntermediateField

namespace ArtinGaloisNs1676
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem artin_galois_prop_lem_982 (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem artin_galois_eq_lem_6076 (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end ArtinGaloisNs1676

open ArtinGaloisNs1676 in
theorem artin_galois_eq_lem_950 : ArtinGaloisNs1676 := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨artin_galois_prop_lem_982 t, artin_galois_eq_lem_6076 t ht, fun x hx => hclosed x hx⟩

end Arithmetic2.CoreArithmeticNs3454
