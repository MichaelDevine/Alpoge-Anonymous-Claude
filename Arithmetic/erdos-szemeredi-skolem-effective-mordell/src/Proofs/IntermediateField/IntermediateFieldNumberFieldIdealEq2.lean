module
public import Proofs.NumberField.NumberFieldValuationKaehler
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank9
public import Proofs.IntermediateField.IntermediateFieldFinrankLinIndep

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
open NumberField IsDedekindDomain Module

private lemma eq_of_number_field_lem_19 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : IsAbovePlaceInternal v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem aux_lem_32143 : intermediateFieldNumberFieldAlgHomDef_9 := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have h_step_31812 := eq_of_number_field_lem_19 w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, h_step_45814, he₀, h_step_26621⟩ :=
    GaloisIntermediateFieldNs8.number_field_ring_hom_iff_lem (K := L) (L := L₁) w w₁ h_step_31812 (L'' := L₃) w₃ hw₃
  have h_step_3772 : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨aux_sym_2985, _, _, _, _, _, _, κ, -, h_step_34720, h_step_24181, h_step_40017⟩ :=
    GaloisIntermediateFieldNs8.of_number_field_lem_71 (K := L) (L := L₁) (algebraMap K K₁) hK₁ h_step_3772 hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* aux_sym_2985 := (algebraMap K₁ aux_sym_2985).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ aux_sym_2985 (algebraMap L₁ K₁ l) = algebraMap F aux_sym_2985 (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ aux_sym_2985, IsScalarTower.algebraMap_apply L₁ F aux_sym_2985]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F aux_sym_2985) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F aux_sym_2985) ∪ Set.range φ)).comap (algebraMap K₁ aux_sym_2985) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ aux_sym_2985) ⊆ Subfield.closure (Set.range (algebraMap F aux_sym_2985) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ aux_sym_2985)) := by
      rw [h_step_34720]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F aux_sym_2985).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : IsCompositumInternal ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F aux_sym_2985) φ :=
    AuxNs1945.AuxNs5624.alg_hom_of_ring_hom_subfield_lem (algebraMap F aux_sym_2985) φ halg hpq hgen
  obtain ⟨f, h_step_29611, hfc⟩ := AuxNs4712.aux_lem_4996 (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F aux_sym_2985) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ aux_sym_2985 := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun h_step_29611 k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K aux_sym_2985 := φ.toAlgebra
  letI : Algebra K₃ aux_sym_2985 := κ.toAlgebra
  letI : Algebra L₃ aux_sym_2985 := ((algebraMap F aux_sym_2985).comp ι).toAlgebra
  have h_step_41058 : IsAbovePlaceInternal w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [aux_iff_lem_27 _ hc', aux_iff_lem_27 _ hc, h_step_26621 c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, aux_sym_2985, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (h_step_40017 x).symm, IsScalarTower.of_algebraMap_eq fun x => (h_step_24181 x).symm,
    w₄, fun c => h_step_45814 c, h_step_41058, hc1, hfc⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
