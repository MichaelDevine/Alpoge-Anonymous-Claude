import Proofs.Convex.ConvexMatrixDetDefs2

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 AuxNs6218
def aux_sym_8367 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def auxDef_4243 : Prop := auxDef_9058 fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (aux_sym_3558 D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ), aux_sym_8367 s (F * u) = u.det ^ q * aux_sym_8367 s F) ∧ ∀ μ F, AuxNs564 D μ₀ μ F → aux_sym_8367 s (of F) ≠ 0 ∧
    ∀ (γ : aux_sym_5527 n) (β : aux_sym_9078.aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), aux_sym_2832.AuxNs3229 β → aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x) →
      ∀ μ' ∈ aux_sym_94 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = aux_sym_192 β δ (e.σ μ') ∧
        aux_sym_8367 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (aux_sym_9078.den β.1 (e.σ μ').1).det *
          B.D.aux_sym_9256 (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = aux_sym_8367 s (of F)
def auxDef_13417 : Prop := auxDef_9058 fun n D μ₀ g r B _ e => ∀ μ₁ ∈ aux_sym_94 D μ₀,
  (∀ F F', AuxNs564 D μ₀ μ₁ F → AuxNs564 D μ₀ μ₁ F' → ∃ u : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) (MvPolynomial (aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) ℂ),
    AuxNs564 D μ₀ μ₁ (L.map (MvPolynomial.eval (aux_decl_368 (e.σ μ₁))) :) ∧ ∀ μ ∈ aux_sym_94 D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (aux_decl_368 (e.σ μ))) = -L.map (MvPolynomial.eval (aux_decl_368 (e.σ μ)))
def linearMapComplexNormDef : Prop := auxDef_9058 fun n D μ₀ g r B _ e => ∃ (l : aux_sym_9078.AuxNs196 (g + r) ℂ × aux_sym_3583 B.D.n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ) (C : ℝ), ∀ μ ∈ aux_sym_94 D μ₀,
  μ = l (aux_sym_2832.aux_sym_8744 (e.σ μ).1, aux_sym_135 (e.σ μ).2) ∧ ∃ a t, auxDef_4889 D μ₀ a ∧ t ∈ aux_sym_8744 D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • aux_sym_135 t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(aux_sym_2832.aux_sym_9323 (e.σ μ).1 i j).im|) ∧ ∀ F, AuxNs564 D μ₀ μ₀ F → AuxNs564 D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ AuxNs564 D μ₀ μ ((1 + ad D.L ℂ (-(I • aux_sym_135 t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end AuxNs1671
