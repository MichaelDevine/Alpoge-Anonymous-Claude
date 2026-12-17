import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixSubmonoid
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def complexDerivDef_12 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ y : aux_decl_822 g ℝ, ∃ F : complexDef_360 g → aux_decl_822 g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ aux_sym_7103 g, (aux_sym_4596 (aux_sym_10930 w) (aux_sym_10930 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → aux_sym_5701 B (aux_sym_10930 w) →
    (aux_sym_5701 μ y → aux_sym_5701 (B ^ c * μ) (F w)) ∧ (aux_sym_5701 μ (F w) → aux_sym_5701 (B ^ c * μ) ((aux_sym_4596 (aux_sym_10930 w) (aux_sym_10930 w) ^ 2) y))
def complexDistExpDef_4 : Prop := ∀ g c₀, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y Z : ℝ),
  AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → Y ≤ Z → ∃ (v : aux_decl_822 g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ aux_sym_5701 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, auxDef_4041 𝔥 (τ false) ∧ AuxNs244 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def submonoidDef_8 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B η : ℝ) (v : aux_decl_822 g ℤ),
  AuxStruct302 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → AuxStruct242 (ρ false) A B → aux_sym_5701 B v → ∀ τ ∈ 𝒯, aux_sym_5701 B (aux_sym_822 (τ false)) →
  aux_sym_4596 (aux_sym_822 (τ false)) (aux_sym_822 (τ false)) (aux_sym_7674 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, AuxNs457 A c γ →
    aux_sym_5701 η ((aux_sym_4596 (aux_sym_822 (aux_sym_47 (ρ false γ).1 (τ false))) (aux_sym_822 (aux_sym_47 (ρ false γ).1 (τ false))) ^ 2) (aux_sym_7674 v))) →
  ∀ τ' ∈ 𝒯, aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false)) (aux_sym_7674 v) = 0
def expDef_59 : Prop := ∀ g c₀, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ),
  AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), auxDef_4041 𝔥 (τ false) ∧
    AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, aux_sym_5787 𝔥 (τ' false)
def primeExpDef : Prop := ∀ g c₀, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ) (α κ : aux_sym_5458 g) b 𝔥 N v
  (K : ℕ), AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, auxDef_4041 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ aux_sym_5808 g → (fun j => cond j (aux_sym_47 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (aux_sym_47 κ.1 b) → s true ≠ aux_sym_47 κ.1 (s false) →
  aux_sym_270 (s false) (Y ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 →
    ∀ v' : aux_decl_822 g ℤ, aux_sym_907 K c fun γ =>
      aux_sym_4569 l (auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹))
def primeExpDef_3 : Prop := ∀ g c₀, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ) (α : aux_sym_5458 g) (T : G) 𝔥 N v
  (K : ℕ), AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, auxDef_4041 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (aux_sym_47 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → aux_sym_2941 ((ρ false T).1 - 1) →
  aux_sym_270 (s false) (Y ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 →
    aux_sym_907 K c fun γ => aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1))

end aux_sym_9078.aux_sym_6091
