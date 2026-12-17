import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixDet46
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def submoduleLinIndepCardDef : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, aux_sym_8218 z ∈ Submodule.span ℚ (aux_sym_8218 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def auxDef_5569 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → aux_decl_822 g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → auxDef_8998 y → 2 ≤ B → (∀ k γ, AuxNs457 A k γ → aux_sym_5701 (B ^ (k + 1)) (y γ)) →
  ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ φ : aux_decl_822 g ℤ →+ aux_decl_822 g ℤ,
    (∀ γ, aux_sym_4569 l (φ (y γ))) ∨ aux_sym_907 K c fun γ => aux_sym_4569 l (φ (y γ))
def linIndepSubmonoidDef : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G) (y : aux_decl_822 g ℤ) (B : ℝ), 2 ≤ B →
  aux_sym_5701 B y → (∀ a ∈ A, aux_sym_5701 B (σ a).1 ∧ aux_sym_5701 B (σ a)⁻¹.1 ∧ aux_sym_5701 B (σ' a).1 ∧ aux_sym_5701 B (σ' a)⁻¹.1) →
  (∀ k γ, AuxNs457 A k γ → aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) ∧ aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ)) ∧
    aux_sym_5701 ((B ^ c) ^ (k + 1)) (auxDef_6169 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, AuxNs457 A c (w i)) ∧
    LinearIndependent ℝ (fun i => aux_sym_7674 (auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      aux_sym_7674 (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹) ∈ submoduleDef_133 (Set.range fun i => auxDef_6169 (σ (w i)) * y * auxDef_6169 (σ' (w i))⁻¹)
def traceDef : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ aux_sym_3620.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 g, ∃ H : aux_decl_822 g ℝ, H.PosDef ∧
  (∀ y z, aux_sym_1120 y (auxDef_2845 (aux_sym_822 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (B ^ 2) H ∧ aux_sym_5701 (B ^ 2) H⁻¹) ∧
  ∀ A B : AuxNs196 g ℝ, (fun p : aux_sym_6975 g × aux_sym_6975 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * aux_sym_822 τ * B * aux_sym_822 τ * J (Fin g) ℝ).trace
def auxDef_11482 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ aux_sym_3620.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, aux_sym_5787 𝔩 τ → AuxNs244 𝔩 N v → aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ) (aux_sym_7674 v) = 0 ∧
  (∀ y, aux_sym_1120 (y * aux_sym_7674 v - aux_sym_7674 v * y) (auxDef_2845 (aux_sym_822 τ) (y * aux_sym_7674 v - aux_sym_7674 v * y)) ≤ 4 * N ^ 2 * aux_sym_1120 y (auxDef_2845 (aux_sym_822 τ) y)) ∧
  (∀ B, 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * N * B ^ 4) v) ∧ (∀ x, aux_sym_4596 x x (aux_sym_7674 v) = 0 → x ∈ aux_sym_4713 𝔩.normalizer) ∧
  ∀ (α : aux_sym_5458 g) h_step_24355, aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355 → AuxNs244 h_step_24355 N (auxDef_6169 α * v * auxDef_6169 α⁻¹)
def linIndepDef_6 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → aux_decl_822 g ℤ) (B : ℝ), aux_sym_5787 𝔩 τ → AuxNs244 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, aux_sym_5701 B (x i)) → LinearIndependent ℝ (fun i => aux_sym_7674 (x i)) →
  Stab (aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ)) (Set.range x) → (∀ y ∈ submoduleDef_133 (Set.range x), y * aux_sym_7674 v = aux_sym_7674 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, aux_sym_4569 l (x i * v - v * x i)) → l ∣ m
def auxDef_1819 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, AuxStruct302 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, AuxStruct242 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, aux_sym_5787 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : aux_decl_822 g ℤ), (∀ γ, aux_sym_4569 l (auxDef_6169 (ρ true γ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def submonoidDef_12 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  AuxStruct302 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → AuxStruct242 (ρ false) A B → aux_sym_5701 B (aux_decl_677 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → aux_sym_2941 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, aux_sym_5787 𝔥 (s false) →
  AuxNs244 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def auxDef_10884 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 𝔥 h_step_36266 (N : ℕ), AuxStruct302 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, auxDef_4041 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → auxDef_4041 h_step_36266 (τ false) → AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N →
  aux_sym_5787 h_step_36266 (s false) → aux_sym_270 (s false) ((N + 2) ^ c)

end aux_sym_9078.aux_sym_6091
