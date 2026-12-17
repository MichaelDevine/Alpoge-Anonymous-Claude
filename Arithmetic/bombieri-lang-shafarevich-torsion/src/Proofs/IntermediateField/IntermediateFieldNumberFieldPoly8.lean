module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra aux_sym_7787 ℂ]

def intermediateFieldDef_79 {J : Type} (t : J → ℂ) : IntermediateField aux_sym_7787 ℂ :=
  (algebraicClosure (adjoin aux_sym_7787 (Set.range t)) ℂ).restrictScalars aux_sym_7787

theorem aux_sym_4210 {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ intermediateFieldDef_79 t ↔ auxDef_11208 t z :=
  mem_algebraicClosure_iff

def intermediateFieldSubfieldComplexDef_3 (B : IntermediateField aux_sym_7787 ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem iff_of_intermediate_field_complex_lem {B : IntermediateField aux_sym_7787 ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ intermediateFieldSubfieldComplexDef_3 B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem mem_of_intermediate_field_complex_lem_3 {B : IntermediateField aux_sym_7787 ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ intermediateFieldSubfieldComplexDef_3 B t :=
  iff_of_intermediate_field_complex_lem.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem mem_of_intermediate_field_complex_lem_2 (B : IntermediateField aux_sym_7787 ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : auxDef_11208 t z) : z ∈ intermediateFieldSubfieldComplexDef_3 B t := by
  rw [iff_of_intermediate_field_complex_lem]
  have hle : (adjoin aux_sym_7787 (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin aux_sym_7787 (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars aux_sym_7787) hx
  let : Algebra (adjoin aux_sym_7787 (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin aux_sym_7787 (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin aux_sym_7787 (Set.range t)) hz

theorem of_complex_lem_677 {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin aux_sym_7787 (Set.range t)) := by
  have hQ : Cardinal.mk aux_sym_7787 ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le aux_sym_7787 (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem of_intermediate_field_complex_lem_9 (B : IntermediateField aux_sym_7787 ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (intermediateFieldSubfieldComplexDef_3 B t) := by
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

theorem of_intermediate_field_complex_lem_2 {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent aux_sym_7787 u)
    (B : IntermediateField aux_sym_7787 ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent aux_sym_7787 (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
