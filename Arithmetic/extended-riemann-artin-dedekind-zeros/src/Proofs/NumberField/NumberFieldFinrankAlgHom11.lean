module

public import Proofs.Galois.GaloisIntermediateFieldNumberField49
public import Proofs.Galois.GaloisNumberFieldFinrank4
public import Proofs.Galois.GaloisNumberFieldFinrankExists
public import Proofs.NumberField.NumberFieldAlgHomComplexEq
public import Proofs.NumberField.NumberFieldMatrixAlgHom3
public import Proofs.NumberField.NumberFieldTraceFinrank3
public import Proofs.NumberField.NumberFieldFinrankComplex2
public import Proofs.NumberField.NumberFieldFinrankLinearMap3
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq25

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

theorem aux_lem_14647 (h : galoisNumberFieldAlgHomDef) : galoisIntermediateFieldNumberFieldDef_5 := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : complexDef_277 (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (finrank_complex_exists_of_galois_lem h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      algHomComplexDerivDef (complexDef_448 ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (finrank_complex_exists_of_galois_lem h ρ)
    rw [eq_of_alg_hom_complex_lem_13 hf h1]
    exact (ENat.coe_toNat (ne_of_complex_lem h1 s₀)).symm
  have aux_sym_1264 : complexProdDef_16 N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := finrank_complex_eq_of_alg_hom_lem ρ ρ' e
      have key : ∀ f, algHomComplexDerivDef (complexDef_448 ρ) (Module.finrank ℂ ρ.invariants) f →
          algHomComplexDerivDef (complexDef_448 ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (finrank_complex_exists_of_galois_lem h ρ)))
      change (analyticOrderAt (Classical.choose (finrank_complex_exists_of_galois_lem h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (finrank_complex_exists_of_galois_lem h ρ)
      have h2 := Classical.choose_spec (finrank_complex_exists_of_galois_lem h σ)
      obtain ⟨hc, hm⟩ := finrank_complex_eq_of_alg_hom_lem_3 ρ σ
      have h3 : algHomComplexDerivDef (complexDef_448 (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (finrank_complex_exists_of_galois_lem h ρ) * Classical.choose (finrank_complex_exists_of_galois_lem h σ)) := by
        rw [hc, hm]
        exact of_alg_hom_complex_lem_8 h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := finrank_complex_eq_lem_3 aux_sym_1264
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf aux_sym_8200
    rw [hN V ρ f (finrank_complex_of_galois_lem ρ P hP f hf aux_sym_8200), hτ]
  · intro M Z aux_sym_5944 h_step_8169
    rw [hN _ _ Z (galois_finrank_of_intermediate_field_lem M Z aux_sym_5944 h_step_8169), hτ, finrank_complex_of_subgroup_lem]

end

end aux_sym_10207.AuxNs5906
