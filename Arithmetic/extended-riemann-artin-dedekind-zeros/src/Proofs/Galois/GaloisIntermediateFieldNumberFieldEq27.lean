module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisIntermediateFieldNumberField45
public import Proofs.Galois.GaloisNumberFieldPlaceIff3
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace aux_sym_10207.AuxNs6470.AuxNs2100

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem eq_of_subgroup_lem_21 (K' : Subgroup Gal(M/ℚ)) :
    algHomSubgroupDef_2 (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem complex_eq_of_subgroup_lem_5 {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    subgroupComplexDef_12 H (1 : H →* ℂˣ) = subgroupComplexDef_12 H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem ring_hom_alg_hom_eq_of_galois_lem {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem number_field_complex_lt_of_ring_hom_lem (hR : galoisNumberFieldPlaceDef) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (complexSumDef_24 (subgroupComplexDef_12 K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (subgroupComplexDef_12 K' (1 : K' →* ℂˣ) 1 + subgroupComplexDef_12 K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (subgroupComplexDef_12 K' (1 : K' →* ℂˣ) 1 - subgroupComplexDef_12 K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := eq_of_subgroup_lem_21 K'
  have hind : subgroupComplexDef_12 K' (1 : K' →* ℂˣ) = subgroup_complex_aux (algHomSubgroupDef_2 (IntermediateField.fixedField K') M)
      (complexDef_201 (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← complex_eq_of_subgroup_lem_5 hsub]
    funext g
    simp only [subgroupComplexDef_12, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have h_step_38824 : c.aux_sym_4017.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v aux_sym_6589
    obtain ⟨φ', τ', hφ', hτ'⟩ := ring_hom_alg_hom_eq_of_galois_lem (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 aux_sym_6589 (MonoidHom.one_apply τ')
  have hch : subgroupComplexDef_12 (algHomSubgroupDef_2 (IntermediateField.fixedField K') M)
      (complexDef_590 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        subgroupComplexDef_12 K' (1 : K' →* ℂˣ) := by
    rw [show complexDef_590 (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact complex_eq_of_subgroup_lem_5 hsub
  obtain ⟨g1, g2⟩ := AuxNs135.complex_card_of_number_field_lem (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [h_step_38824, Nat.sub_zero, hch] at g1
  rw [h_step_38824, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, AuxNs135.eq_of_galois_complex_lem _ hs, AuxNs135.complex_exp_eq_of_galois_lem hs]

end aux_sym_10207.AuxNs6470.AuxNs2100
