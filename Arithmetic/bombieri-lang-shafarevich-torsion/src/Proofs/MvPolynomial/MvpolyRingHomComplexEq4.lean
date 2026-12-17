module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private lemma complex_eval_eq_of_mvpoly_lem_3 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma ring_hom_complex_iff_of_mvpoly_lem_2 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [complex_eval_eq_of_mvpoly_lem_3, Pi.zero_apply]

theorem aux_lem_30760 : auxDef_5070 := by
  intro hcyc aux_sym_9549 g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk aux_sym_1427 σ hσ
  obtain ⟨φ, hφ⟩ := aux_sym_9549 L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have h_step_18826 : φ (complexExpDef_8 M 1) = complexExpDef_8 M k := by
    rw [← hζ₁, hφ, aux_sym_1427 ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', h_step_30039, hrel⟩ := hconj φ k hk h_step_18826 σ hσ τ hτ
  obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ aux_sym_6518, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_7, ring_hom_complex_iff_of_mvpoly_lem_2,
      ring_hom_complex_iff_of_mvpoly_lem_2, hrel, map_map, hcomp]
  · rw [h_step_30039, h_step_30784]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end aux_sym_5167.aux_sym_6953
