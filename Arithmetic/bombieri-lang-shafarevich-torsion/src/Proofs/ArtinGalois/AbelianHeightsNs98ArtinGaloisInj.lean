module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408

theorem artin_galois_prop_of_inj_lem_24 {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_prop_lem_338 {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField ArtinGaloisStruct462 ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact artin_galois_prop_of_inj_lem_24 (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem artin_galois_prop_lem_1724 {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent ArtinGaloisStruct462 t) :
    AlgebraicIndependent (⊥ : IntermediateField ArtinGaloisStruct462 ℂ) t := by
  refine artin_galois_prop_of_inj_lem_24 (IntermediateField.botEquiv ArtinGaloisStruct462 ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv ArtinGaloisStruct462 ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv ArtinGaloisStruct462 ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra ArtinGaloisStruct462 ℂ] in
theorem matrix_linear_mem_lem_1868 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Φ]
    [Algebra ArtinGaloisStruct462 Ω] (i₁ i₂ : F →ₐ[ArtinGaloisStruct462] Φ) (l : Φ →ₐ[ArtinGaloisStruct462] Ω)
    (h : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range i₁ ∪ Set.range i₂))

theorem artin_galois_prop_lem_224 (h₀ : ArtinGaloisNs2030) {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ}
    {T : Fin g → F} (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T) (b b' : F →ₐ[ArtinGaloisStruct462] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : PolynomialRingsNs102 b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F := hT.2
  exact h₀ ArtinGaloisStruct462 F F ℂ b g T inferInstance h

end Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
