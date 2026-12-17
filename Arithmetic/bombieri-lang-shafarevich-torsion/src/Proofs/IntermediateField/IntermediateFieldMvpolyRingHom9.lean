module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104

theorem of_ring_hom_alg_hom_lem_22 {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra aux_sym_7787 ℂ]

theorem of_intermediate_field_ring_hom_lem {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField aux_sym_7787 ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact of_ring_hom_alg_hom_lem_22 (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem intermediate_field_complex_lem_2 {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent aux_sym_7787 t) :
    AlgebraicIndependent (⊥ : IntermediateField aux_sym_7787 ℂ) t := by
  refine of_ring_hom_alg_hom_lem_22 (IntermediateField.botEquiv aux_sym_7787 ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv aux_sym_7787 ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv aux_sym_7787 ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra aux_sym_7787 ℂ] in
theorem aux_mem_lem_1837 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ]
    [Algebra aux_sym_7787 Ω] (i₁ i₂ : F →ₐ[aux_sym_7787] Φ) (l : Φ →ₐ[aux_sym_7787] Ω)
    (h : IntermediateField.adjoin aux_sym_7787 (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin aux_sym_7787 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin aux_sym_7787 (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin aux_sym_7787 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin aux_sym_7787 (Set.range i₁ ∪ Set.range i₂))

theorem of_complex_lem_62 (h₀ : AuxNs4365) {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ}
    {T : Fin g → F} (hT : AuxNs146 aux_sym_7787 T) (b b' : F →ₐ[aux_sym_7787] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : AuxNs412 b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower aux_sym_7787 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin aux_sym_7787 (Set.range T)) F := hT.2
  exact h₀ aux_sym_7787 F F ℂ b g T inferInstance h

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
