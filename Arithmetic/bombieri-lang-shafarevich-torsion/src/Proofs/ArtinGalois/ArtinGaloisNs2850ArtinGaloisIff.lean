module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra ArtinGaloisStruct462 ℂ]

def IsArtinGaloisIffPred128 {J : Type} (t : J → ℂ) : IntermediateField ArtinGaloisStruct462 ℂ :=
  (algebraicClosure (adjoin ArtinGaloisStruct462 (Set.range t)) ℂ).restrictScalars ArtinGaloisStruct462

theorem artin_galois_iff_lem_304 {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ IsArtinGaloisIffPred128 t ↔ IsMvpolyPolyExistsPred264 t z :=
  mem_algebraicClosure_iff

def IsArtinGaloisIffPred108 (B : IntermediateField ArtinGaloisStruct462 ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem artin_galois_iff_lem_164 {B : IntermediateField ArtinGaloisStruct462 ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ IsArtinGaloisIffPred108 B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem artin_galois_mem_lem_764 {B : IntermediateField ArtinGaloisStruct462 ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ IsArtinGaloisIffPred108 B t :=
  artin_galois_iff_lem_164.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem artin_galois_mem_lem_436 (B : IntermediateField ArtinGaloisStruct462 ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : IsMvpolyPolyExistsPred264 t z) : z ∈ IsArtinGaloisIffPred108 B t := by
  rw [artin_galois_iff_lem_164]
  have hle : (adjoin ArtinGaloisStruct462 (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin ArtinGaloisStruct462 (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars ArtinGaloisStruct462) hx
  let : Algebra (adjoin ArtinGaloisStruct462 (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin ArtinGaloisStruct462 (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin ArtinGaloisStruct462 (Set.range t)) hz

theorem artin_galois_prop_lem_2266 {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin ArtinGaloisStruct462 (Set.range t)) := by
  have hQ : Cardinal.mk ArtinGaloisStruct462 ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le ArtinGaloisStruct462 (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem artin_galois_prop_lem_1738 (B : IntermediateField ArtinGaloisStruct462 ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IsArtinGaloisIffPred108 B t) := by
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  have hK : Cardinal.mk (adjoin B (Set.range t)) ≤ Cardinal.aleph0 :=
    (cardinalMk_adjoin_le B (Set.range t)).trans (max_le (max_le hB hs) le_rfl)
  have : Module.IsTorsionFree (adjoin B (Set.range t)) (algebraicClosure (adjoin B (Set.range t)) ℂ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hL := Algebra.IsAlgebraic.cardinalMk_le_max (adjoin B (Set.range t))
    (algebraicClosure (adjoin B (Set.range t)) ℂ)
  exact Cardinal.mk_le_aleph0_iff.mp (hL.trans (max_le hK le_rfl))

theorem artin_galois_prop_lem_226 {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent ArtinGaloisStruct462 u)
    (B : IntermediateField ArtinGaloisStruct462 ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
