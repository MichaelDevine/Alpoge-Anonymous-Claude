import Proofs.MvPolynomial.MvpolyPolyMatrix227

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex aux_sym_6671.AuxStruct54

def AuxNs427 {D : AuxStruct54} (c : D.AuxNs3719) : Prop := ∃ π : Fin 5 → aux_sym_5046 D.n ℚ, (∀ j, π 4 *ᵥ aux_sym_7755 (c.N j) = aux_sym_7755 (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.AuxNs199 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def auxDef_8329 : Prop := ∀ D : AuxStruct54, ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧ (∀ c ∈ 𝒞, AuxNs427 c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, ∃ c ∈ 𝒞, aux_sym_47 γ y ∈ c.set
def complexNormExpDef_22 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.AuxNs3719, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ complexNormFinsetDef_15 D θ 𝒯 y ∧ complexNormFinsetDef_15 D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def auxDef_8545 : Prop := auxDef_8329 → complexNormExpDef_22 → auxDef_5346
def AuxNs6120 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (k : ℕ), (∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.AuxNs199 D α → D.AuxNs199 D β → C.AuxNs1714 σ x x' u → C.AuxNs1714 σ (aux_sym_192 D α x) x'' u'' → aux_sym_5838 u u'' α β →
    ∀ i j, σ (C.θ 3 (aux_sym_192 D α x) i / (D.aux_sym_9256 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (aux_sym_192 D β x') i / (D.aux_sym_9256 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end aux_sym_6671.H
