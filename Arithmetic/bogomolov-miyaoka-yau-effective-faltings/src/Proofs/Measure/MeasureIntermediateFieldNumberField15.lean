import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aux_lem_2429 : AuxNs320 := by
  intro Λ _ G N hsep
  classical
  set I : Ideal Λ[X] := Ideal.span {G, derivative G} with hI
  suffices h : C N ∈ I.radical by
    obtain ⟨e, he⟩ := h
    exact ⟨e, by simpa [AuxNs3129, map_pow] using he⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hIQ, hQ⟩
  by_contra hN
  let K := FractionRing (Λ[X] ⧸ Q)
  let ψ : Λ[X] →+* K := (algebraMap (Λ[X] ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let ρ : Λ →+* K := ψ.comp C
  have hψ : ∀ p : Λ[X], (p.map ρ).eval (ψ X) = ψ p := by
    intro p
    rw [eval_map]
    have : eval₂RingHom ρ (ψ X) = ψ := by
      ext a <;> simp [ρ]
    exact congrArg (fun f : Λ[X] →+* K => f p) this
  have aux_sym_6647 : ∀ p ∈ I, ψ p = 0 := by
    intro p hp
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ hp)]
  have h_step_46271 : ρ N ≠ 0 := by
    intro h0
    apply hN
    have h1 : algebraMap (Λ[X] ⧸ Q) K (Ideal.Quotient.mk Q (C N)) = 0 := h0
    rw [← map_zero (algebraMap (Λ[X] ⧸ Q) K)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ K h1)
  obtain ⟨a, b, hab⟩ := hsep K ρ h_step_46271
  have h := congrArg (eval (ψ X)) hab
  rw [derivative_map] at h
  simp only [eval_add, eval_mul, eval_one, hψ] at h
  rw [aux_sym_6647 G (Ideal.subset_span (by simp)),
    aux_sym_6647 (derivative G) (Ideal.subset_span (by simp))] at h
  simp at h

end aux_sym_5167.aux_sym_7962.AuxNs1254
