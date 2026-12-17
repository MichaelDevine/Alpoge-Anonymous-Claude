import Proofs.Scheme.SchemeNumberFieldMatrix

set_option autoImplicit false

open AuxNs4536 NumberField ComplexEmbedding

theorem aux_sym_9716.P.aux_sym_10541 : aux_sym_9716.aux_sym_8238 := by
  unfold aux_sym_9716.aux_sym_8238 aux_sym_9716.complexDef_637
  refine ⟨fun ζ hζ => ⟨ζ⁻¹, fun e => ?_⟩, fun F _ hF x hx => ?_⟩
  · obtain ⟨n, hn, aux_sym_5406⟩ := hζ.exists_pow_eq_one
    have h1 : ‖e ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, aux_sym_5406, map_one]) hn.ne'
    rw [map_inv₀]
    exact Complex.inv_eq_conj h1
  · rcases hF with hF | hF
    · refine ⟨x, fun e => ?_⟩
      have hr := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F aux_sym_335))
      have h' : e x = ((hr.embedding ⟨x, hx⟩ : ℝ) : ℂ) := (hr.coe_embedding_apply ⟨x, hx⟩).symm
      first
        | rw [h', Complex.conj_ofReal]
        | (rw [h']; simp)
    · refine ⟨(IsCMField.complexConj F ⟨x, hx⟩ : aux_sym_335), fun e => ?_⟩
      have h := IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F aux_sym_335)) ⟨x, hx⟩
      first
        | exact h
        | simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h
