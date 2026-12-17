import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_6398 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ aux_sym_3620.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ →
  (∀ N, AuxNs143 c τ → AuxNs313 (aux_sym_212 𝔩) N → aux_sym_2859.aux_sym_270 (aux_sym_212 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → aux_sym_2859.aux_sym_270 (aux_sym_212 𝔩) X → ∃ N : ℕ, AuxNs313 (aux_sym_212 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def auxDef_1263 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ aux_sym_3620.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), AuxNs143 c τ → AuxNs85 𝔩 τ →
  AuxNs313 (aux_sym_212 𝔩) N → N ≤ X → aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) X → ∃ N', AuxStruct232 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def auxDef_11384 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ aux_sym_3620.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : aux_sym_5458 g) D v, AuxNs143 c τ → aux_sym_5787 𝔫 τ →
  aux_sym_5787 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ aux_sym_179 𝔫 τ → AuxNs143 c (aux_sym_47 γ.1 τ') → AuxNs244 𝔷 D v →
  ∀ a b i j, |((γ.1 * aux_sym_387 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def traceFinsetCardDef : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ aux_sym_3620.E 15 R₀ ∧
  ∀ (τ : aux_sym_3628 g) (X Y : ℕ), AuxNs143 c τ → ∃ S : Finset (aux_sym_3628 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : aux_sym_5458 g), AuxNs458 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X → τ' ∈ aux_sym_179 𝔫 τ → AuxNs2409 𝔫 t τ' →
    |(t * t).trace| ≤ Y → AuxNs143 c (aux_sym_47 γ.1 τ') → aux_sym_47 γ.1 τ' ∈ S
def finrankFinsetCardDef_2 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) (S : Finset (aux_sym_3628 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, aux_sym_34 k σ → ∃ (τ' : aux_sym_3628 g) (u : _) (γ : aux_sym_5458 g), AuxNs1714 σ τ τ' u ∧ aux_sym_47 γ.1 τ' ∈ S) →
  ∃ k₁, AuxStruct101 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def auxDef_5483 : Prop := ∀ g, ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ aux_sym_3620.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, aux_sym_5787 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
  AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end aux_sym_9078.aux_sym_7320
