import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10
import Proofs.MvPolynomial.MvpolyMatrixTrace7

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev AuxStruct297 := IntermediateField ℚ ℂ
abbrev aux_sym_212 (𝔩 : Lie g) : Set (AuxNs196 g ℚ) := (𝔩 : Set (AuxNs196 g ℚ))
def auxDef_4665 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def AuxStruct101 (M : ℕ) (k : AuxStruct297) (τ : aux_sym_3628 g) : Prop := τ ∈ aux_sym_5808 g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, aux_sym_177 M c₀ τ c ∈ k
def AuxNs211 (M : ℕ) (k : AuxStruct297) (τ : aux_sym_3628 g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * aux_sym_9136 M τ i ∈ k ∧ IsIntegral ℤ (s * aux_sym_9136 M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * aux_sym_9136 M τ i)‖ ≤ Real.exp η
def aux_sym_34 (k : AuxStruct297) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def auxDef_751 (𝔥 : Lie g) (τ : aux_sym_3628 g) : Prop := aux_sym_7570 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ aux_decl_364 τ
def AuxStruct232 (τ : aux_sym_3628 g) (N : ℕ) : Prop := ∃ 𝔥, auxDef_751 𝔥 τ ∧ AuxNs313 (aux_sym_212 𝔥) N
def AuxNs85 (𝔩 : Lie g) (τ : aux_sym_3628 g) : Prop := AuxNs458 𝔩 τ ∧ 𝔩 ≤ aux_decl_364 τ ∧ aux_sym_179 𝔩 τ = aux_sym_179 (aux_decl_364 τ) τ
def AuxNs2409 (𝔫 : Lie g) (t : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : Prop := aux_sym_345 t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * aux_sym_345 t = aux_sym_345 t * A → aux_sym_822 τ * toR A = toR A * aux_sym_822 τ

def auxDef_37 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) k η, AuxStruct101 M k τ → AuxNs211 M k τ η →
  ∃ N, AuxStruct232 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def auxDef_13293 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) k 𝔫 X, AuxStruct101 M k τ → AuxNs458 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → 𝔫 ≠ ⊥ →
  AuxNs313 (aux_sym_212 𝔫) X → ∃ (τ₁ : aux_sym_3628 g) (k₁ : AuxStruct297), AuxStruct101 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (aux_decl_364 τ₁) < Module.finrank ℚ (aux_decl_364 τ) ∧ ∀ N₁, AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def aux_sym_6091 : Prop := ∀ g, AuxNs1460 fun M => ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) k N, AuxStruct101 M k τ → AuxStruct232 τ N →
  AuxNs211 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    aux_sym_2859.matrixSubmoduleDef (aux_sym_212 𝔫) ∧ 𝔫 ≤ aux_decl_364 τ ∧ aux_sym_5787 𝔫 τ ∧ AuxNs313 (aux_sym_212 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def AuxNs280 : Prop := ∀ g, ∀ τ ∈ aux_sym_5808 g, aux_sym_2859.aux_sym_8435 (-J (Fin g) ℤ) (-aux_sym_822 τ) (auxDef_4665 τ)
def auxDef_7556 : Prop := ∀ g, aux_sym_2859.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ aux_sym_5808 g, aux_sym_2859.aux_sym_4578 (-J (Fin g) ℤ) (-aux_sym_822 τ) (auxDef_4665 τ) ∧
  ∀ y : aux_sym_6975 g → ℚ, auxDef_4665 τ (fun i => (y i : ℝ)) = aux_sym_5344 τ y
def AuxNs261 : Prop := ∀ g, ∀ τ ∈ aux_sym_5808 g, aux_sym_2859.auxDef_13887 g (-J (Fin g) ℤ) (auxDef_4665 τ)
def aux_sym_10825 : Prop := ∀ g, AuxNs1460 fun M => ∀ (τ : aux_sym_3628 g) k σ, AuxStruct101 M k τ → aux_sym_34 k σ →
  ∃ u, AuxNs1714 σ τ τ u ∧ (AuxNs1940 4 (u 4) 1 ∨ AuxNs1940 4 (u 4) (-1))
def AuxNs222 : Prop := ∀ g σ (τ : aux_sym_3628 g) u, AuxNs1714 σ τ τ u → (AuxNs1940 4 (u 4) 1 ∨ AuxNs1940 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → aux_sym_2859.matrixDef_165 (-aux_sym_822 τ) N (u N)
def aux_sym_8878 : Prop := ∀ g σ (τ : aux_sym_3628 g) u (N : ℕ), AuxNs1714 σ τ τ u → 0 < N →
  aux_sym_2859.AuxNs415 (-J (Fin g) ℤ) (auxDef_4665 τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, AuxNs85 𝔩 τ → aux_sym_2859.matrixDef_115 (aux_sym_212 𝔩) N (u N)
def aux_sym_2249 : Prop := ∀ g (γ : aux_sym_5458 g) (τ : aux_sym_3628 g), (∀ N, AuxStruct232 τ N → AuxStruct232 (aux_sym_47 γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  AuxStruct101 M k τ → AuxStruct101 M k (aux_sym_47 γ.1 τ) ∧ ∀ η, AuxNs211 M k τ η → AuxNs211 M k (aux_sym_47 γ.1 τ) η
def aux_sym_6404 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : aux_sym_3628 g) k η, AuxNs143 c τ → AuxStruct101 M k τ →
  AuxNs211 M k τ η → ∀ i j, |aux_sym_822 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def aux_sym_2197 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ →
  (∀ N, AuxNs143 c τ → AuxNs313 (aux_sym_212 𝔩) N → aux_sym_2859.aux_sym_270 (aux_sym_212 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → aux_sym_2859.aux_sym_270 (aux_sym_212 𝔩) X → ∃ N : ℕ, AuxNs313 (aux_sym_212 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def AuxNs6370 : Prop := ∀ g, ∀ τ ∈ aux_sym_5808 g, (∃ N, AuxStruct232 τ N) ∧ (∀ 𝔥, auxDef_751 𝔥 τ → aux_sym_5355 𝔥 τ = sd τ) ∧ (∃ 𝔩, AuxNs85 𝔩 τ) ∧
  (∀ 𝔩, AuxNs85 𝔩 τ → ∀ A ∈ aux_decl_364 τ, ∃ B ∈ 𝔩, aux_sym_822 τ * toR (A - B) = toR (A - B) * aux_sym_822 τ) ∧
  ∀ 𝔫 : Lie g, aux_sym_2859.matrixSubmoduleDef (aux_sym_212 𝔫) → 𝔫 ≤ aux_decl_364 τ → aux_sym_5787 𝔫 τ → AuxNs458 𝔫 τ
def AuxNs5460 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), AuxNs143 c τ → AuxNs85 𝔩 τ →
  AuxNs313 (aux_sym_212 𝔩) N → N ≤ X → aux_sym_2859.aux_sym_270 (aux_sym_2859.aux_decl_845 (-aux_sym_822 τ)) X → ∃ N', AuxStruct232 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def auxDef_12343 : Prop := auxDef_369 → auxDef_12687 → AuxNs459 → aux_sym_3740 → AuxNs5713 → auxDef_7556 → AuxNs261 → aux_sym_2859.aux_sym_1531 → aux_sym_2859.aux_sym_753 → aux_sym_2859.aux_sym_3065 →
  aux_sym_10825 → AuxNs222 → aux_sym_8878 → aux_sym_2249 → aux_sym_6404 → AuxNs6370 → AuxNs5460 → auxDef_37

def AuxNs475 : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : AuxNs196 g ℤ), aux_sym_5787 𝔫 τ → 0 < X → aux_sym_345 t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • aux_sym_345 (J (Fin g) ℤ) - aux_sym_345 t) * Y).trace = 0) → ∃ τ₁ ∈ aux_sym_179 𝔫 τ, AuxNs2409 𝔫 t τ₁
def AuxNs249 : Prop := ∀ g (u u' : ℕ → AuxNs196 g ℤ) (𝔩 h_step_24355 : Lie g), (∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1) →
  AuxNs339 u (aux_sym_212 𝔩) (aux_sym_212 h_step_24355) → Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 →
  AuxNs339 u' (aux_sym_212 h_step_24355) (aux_sym_212 𝔩) ∧ ∀ X D, AuxNs313 (aux_sym_212 𝔩) X → AuxNs313 (aux_sym_212 h_step_24355) D → AuxNs313 (aux_sym_212 h_step_24355) X
def aux_sym_1183 : Prop := ∀ g σ (τ τ₁ : aux_sym_3628 g) u 𝔫 t X, AuxNs1714 σ τ τ u → AuxNs458 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X → τ₁ ∈ aux_sym_179 𝔫 τ →
  AuxNs2409 𝔫 t τ₁ → ∃ h_step_31483 t' τ₁' u₁, AuxNs458 h_step_31483 τ ∧ AuxNs313 (aux_sym_212 h_step_31483) X ∧ τ₁' ∈ aux_sym_179 h_step_31483 τ ∧ AuxNs1714 σ τ₁ τ₁' u₁ ∧
    AuxNs2409 h_step_31483 t' τ₁' ∧ (t' * t').trace = (t * t).trace
def auxDef_8364 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : aux_sym_5458 g) D v, AuxNs143 c τ → aux_sym_5787 𝔫 τ →
  aux_sym_5787 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ aux_sym_179 𝔫 τ → AuxNs143 c (aux_sym_47 γ.1 τ') → AuxNs244 𝔷 D v →
  ∀ a b i j, |((γ.1 * aux_sym_387 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def auxDef_8974 : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, aux_sym_5787 𝔫 τ₁ → τ₂ ∈ aux_sym_179 𝔫 τ₁ → AuxNs2409 𝔫 t τ₁ → AuxNs2409 𝔫 t τ₂ → τ₂ = τ₁
def aux_sym_6445 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : aux_sym_3628 g) (X Y : ℕ), AuxNs143 c τ → ∃ S : Finset (aux_sym_3628 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : aux_sym_5458 g), AuxNs458 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X → τ' ∈ aux_sym_179 𝔫 τ → AuxNs2409 𝔫 t τ' →
    |(t * t).trace| ≤ Y → AuxNs143 c (aux_sym_47 γ.1 τ') → aux_sym_47 γ.1 τ' ∈ S
def aux_sym_3388 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) (S : Finset (aux_sym_3628 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, aux_sym_34 k σ → ∃ (τ' : aux_sym_3628 g) (u : _) (γ : aux_sym_5458 g), AuxNs1714 σ τ τ' u ∧ aux_sym_47 γ.1 τ' ∈ S) →
  ∃ k₁, AuxStruct101 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def AuxNs81 : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, AuxNs458 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → 𝔫 ≠ ⊥ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs2409 𝔫 t τ₁ → aux_decl_364 τ₁ < aux_decl_364 τ
def aux_sym_9099 : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, aux_sym_5787 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
  AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def auxDef_4158 : Prop := auxDef_369 → auxDef_12687 → AuxNs459 → aux_sym_11004 → auxDef_1901 → aux_sym_10825 → aux_sym_2249 → AuxNs475 → aux_sym_1183 → aux_sym_6445 → aux_sym_3388 → AuxNs81 → aux_sym_9099 → auxDef_13293
def AuxNs1892 : Prop := (∀ g M d (τ : aux_sym_3628 g), 0 < M → τ ∈ aux_sym_5808 g → (AuxNs823 ⊥ M d τ → 0 < d ∧ ∃ k, AuxStruct101 M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def auxDef_3359 : Prop := AuxNs6370 → AuxNs1892 → auxDef_37 → auxDef_13293 → aux_sym_6091 → aux_sym_7375

end aux_sym_9078.aux_sym_7320
