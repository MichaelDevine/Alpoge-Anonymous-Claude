module
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132
public import Proofs.ArtinGalois.ArtinGaloisConstantsNsConstantsArtinGaloisEq
public import Proofs.ArtinGalois.NeronArtinGalois180
public import Proofs.ArtinGalois.ArtinGaloisNs2570ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
open NumberField IsDedekindDomain Module

private lemma ideal_eq_of_prime_spectrum_lem_10 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : IsAbovePlace v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem artin_galois_eq_lem_10158 : PrimeSpectrumStruct32 := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have h_eq_hyp_5534 := ideal_eq_of_prime_spectrum_lem_10 w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, h_lt_hyp_1894, he₀, h_step_hyp_30152⟩ :=
    ArtinGaloisConstantsNs.PrimeSpectrumValPrimeSpectrumStruct (K := L) (L := L₁) w w₁ h_eq_hyp_5534 (L'' := L₃) w₃ hw₃
  have h_step_hyp_4280 : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨val_fld_1698, _, _, _, _, _, _, κ, -, h_step_hyp_39286, h_mem_hyp_1908, h_le_hyp_11166⟩ :=
    ArtinGaloisConstantsNs.artin_galois_prop_lem_2378 (K := L) (L := L₁) (algebraMap K K₁) hK₁ h_step_hyp_4280 hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* val_fld_1698 := (algebraMap K₁ val_fld_1698).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ val_fld_1698 (algebraMap L₁ K₁ l) = algebraMap F val_fld_1698 (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ val_fld_1698, IsScalarTower.algebraMap_apply L₁ F val_fld_1698]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F val_fld_1698) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F val_fld_1698) ∪ Set.range φ)).comap (algebraMap K₁ val_fld_1698) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ val_fld_1698) ⊆ Subfield.closure (Set.range (algebraMap F val_fld_1698) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ val_fld_1698)) := by
      rw [h_step_hyp_39286]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F val_fld_1698).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : IsCompositum ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F val_fld_1698) φ :=
    AbelianHeightsNs164.ArtinGaloisNs2570.artin_galois_prop_lem_1260 (algebraMap F val_fld_1698) φ halg hpq hgen
  obtain ⟨f, h_step_hyp_33618, hfc⟩ := CoreArithmeticNs2758.schemes_curves_le_lem_68 (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F val_fld_1698) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ val_fld_1698 := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun h_step_hyp_33618 k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K val_fld_1698 := φ.toAlgebra
  letI : Algebra K₃ val_fld_1698 := κ.toAlgebra
  letI : Algebra L₃ val_fld_1698 := ((algebraMap F val_fld_1698).comp ι).toAlgebra
  have h_step_hyp_46486 : IsAbovePlace w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [val_iff_lem_4 _ hc', val_iff_lem_4 _ hc, h_step_hyp_30152 c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, val_fld_1698, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (h_le_hyp_11166 x).symm, IsScalarTower.of_algebraMap_eq fun x => (h_mem_hyp_1908 x).symm,
    w₄, fun c => h_lt_hyp_1894 c, h_step_hyp_46486, hc1, hfc⟩

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
