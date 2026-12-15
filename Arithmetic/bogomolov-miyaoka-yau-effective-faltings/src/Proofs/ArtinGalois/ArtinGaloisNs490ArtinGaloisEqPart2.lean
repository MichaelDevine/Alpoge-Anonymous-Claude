import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs826

theorem artin_galois_eq_lem_1894 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (a b : Ω) :
    adjoin k {(⟨a, subset_adjoin k _ (by simp)⟩ : adjoin k ({a, b} : Set Ω)),
      ⟨b, subset_adjoin k _ (by simp)⟩} = ⊤ := by
  apply map_injective (adjoin k ({a, b} : Set Ω)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, Set.image_pair]
  rfl

end ArtinGaloisNs826

theorem ArtinGaloisNs826 : WittSubspaceStruct154 := by
  intro k _ G
  let x0 : AlgebraicClosure (RatFunc k) := algebraMap (RatFunc k) _ RatFunc.X
  obtain ⟨sumDef_200, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x0 G) two_pos
  let E := adjoin k ({x0, sumDef_200} : Set (AlgebraicClosure (RatFunc k)))
  refine ⟨E, inferInstance, inferInstance, ⟨x0, subset_adjoin k _ (by simp)⟩,
    ⟨sumDef_200, subset_adjoin k _ (by simp)⟩, ?_, ?_, ArtinGaloisNs826.artin_galois_eq_lem_1894 x0 sumDef_200⟩
  · have h1 : Transcendental k x0 :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
        RatFunc.transcendental_X
    exact fun h ↦ h1 ((isAlgebraic_algHom_iff E.val E.val.injective).2 h)
  · apply Subtype.val_injective
    rw [IntermediateField.coe_pow]
    change sumDef_200 ^ 2 = E.val (aeval _ G)
    rw [← aeval_algHom_apply]
    exact hy0

end Arithmetic2.MilnorWood.ArtinGaloisNs490
