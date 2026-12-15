module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma witt_subspace_eq_of_mvpoly_poly_lem_328 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma polynomial_rings_iff_of_mvpoly_poly_lem_86 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [witt_subspace_eq_of_mvpoly_poly_lem_328, Pi.zero_apply]

theorem polynomial_rings_eq_lem_6838 : IsPolynomialRingsLtPred62 := by
  intro hcyc schemes_curves_eq_lem_3492 g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk matrix_linear_exists_of_surj_lem σ hσ
  obtain ⟨φ, hφ⟩ := schemes_curves_eq_lem_3492 L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have h_step_hyp_21298 : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k := by
    rw [← hζ₁, hφ, matrix_linear_exists_of_surj_lem ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', h_step_hyp_34084, hrel⟩ := hconj φ k hk h_step_hyp_21298 σ hσ τ hτ
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ inf_place_fld_8, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, mvpolyPolyIdealDef_176, mvpolyPolyIdealDef_146, polynomial_rings_iff_of_mvpoly_poly_lem_86,
      polynomial_rings_iff_of_mvpoly_poly_lem_86, hrel, map_map, hcomp]
  · rw [h_step_hyp_34084, h_le_hyp_8596]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end Arithmetic2.AbelianHeights
