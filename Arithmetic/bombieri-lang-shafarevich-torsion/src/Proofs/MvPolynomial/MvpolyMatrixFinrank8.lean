import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Scheme.SchemeIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def auxDef_7296 (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ →
  auxDef_14139 (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) ∧ dim (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) = aux_sym_5355 𝔩 τ
def auxDef_5201 (B : Set (aux_sym_3628 g)) : Prop := ∀ M', ∀ f ∈ complexDef_327 M', ∀ f' ∈ complexDef_327 M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def auxDef_351 (M : ℕ) (B : Set (aux_sym_3628 g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ complexDef_327 M', ∀ f' ∈ complexDef_327 M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def AuxNs407 (M : ℕ) (B : Set (aux_sym_3628 g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 g),
    (∀ i, γ i ∈ aux_sym_472 g M ∧ ∀ τ ∈ B, aux_sym_47 (γ i).1 τ ∈ B) ∧ ∀ Y : AuxNs196 g ℚ, aux_sym_2941 Y →
      A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)
def complexDef_74 (g M : ℕ) : Prop := ∀ W : Set (aux_sym_3628 g), auxDef_14139 (complexDef_327 M) W →
  ∃ (B : Set (aux_sym_3628 g)) (h : aux_sym_3628 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ complexDef_327 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ aux_sym_1032 (aux_sym_472 g M) B) ∧ auxDef_5201 B ∧ (∀ τ ∈ B, AuxNs458 𝔩 τ ∧ B ⊆ aux_sym_179 𝔩 τ) ∧ AuxNs407 M B 𝔩
theorem aux_eq_lem_15441 : auxDef_9491 = ∀ g, AuxNs1460 (auxDef_7296 g) := rfl
theorem aux_eq_lem_456 : aux_sym_122 = ∀ g, AuxNs1460 (complexDef_74 g) := rfl
def AuxNs4472 (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, AuxNs5727 g M' 𝒯
def aux_sym_2561 (σ : ℂ ≃+* ℂ) (u : ℕ → AuxNs196 g ℤ) (N : ℕ) (τ τ' : aux_sym_3628 g) : Prop :=
  ∃ u₁, AuxNs1714 σ τ τ' u₁ ∧ AuxNs1940 N (u₁ N) (u N)
def auxDef_10551 (σ : ℂ ≃+* ℂ) (u : ℕ → AuxNs196 g ℤ) (B X : Set (aux_sym_3628 g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, aux_sym_2561 σ u N τ τ'
def AuxStruct27 (X : Set (aux_sym_3628 g)) (x : aux_sym_3628 g) : Prop := x ∈ X ∧ ∀ γ : aux_sym_5458 g, aux_sym_47 γ.1 x ∈ X → aux_sym_47 γ.1 '' X = X

def auxDef_2370 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ aux_sym_5808 g, ∃ τ₁', aux_sym_2561 σ u N τ₁ τ₁'
def complexSumDef_75 : Prop := ∀ g, (∀ (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℚ) (m : aux_sym_6975 g → ℤ), aux_sym_5344 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * aux_sym_5344 τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (complexDef_327 M : Set (aux_sym_3628 g → ℂ)) ⊆ complexDef_327 M' ∧ aux_sym_472 g M' ≤ aux_sym_472 g M
def auxDef_229 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → F.AuxNs400 (aux_sym_5808 g) (aux_sym_9136 M) 𝒯
def auxDef_11124 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → auxDef_7296 g M ∧ ∀ (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ → ∀ f ∈ complexDef_327 M, ∀ f' ∈ complexDef_327 M,
  (∀ x ∈ aux_sym_179 𝔩 τ, f x * f' x = 0) → (∀ x ∈ aux_sym_179 𝔩 τ, f x = 0) ∨ ∀ x ∈ aux_sym_179 𝔩 τ, f' x = 0
theorem aux_decl_490 (h : auxDef_1590) (h' : auxDef_11124) : auxDef_9491 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def AuxNs195 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u →
  (∃ u', AuxNs1714 σ.symm τ' τ u' ∧ ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1 ∧ AuxNs1940 N (u N * u' N) 1 ∧
    ∀ x x', aux_sym_2561 σ u N x x' ↔ aux_sym_2561 σ.symm u' N x' x) ∧
  ∀ (γ : aux_sym_5458 g) τ'' u'', AuxNs1714 σ (aux_sym_47 γ.1 τ) τ'' u'' → ∃ β : aux_sym_5458 g, τ'' = aux_sym_47 β.1 τ' ∧
    ∀ N, 0 < N → AuxNs1940 N (u'' N * γ.1) (β.1 * u N)
def AuxNs335 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u (M N : ℕ), AuxNs1714 σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.AuxNs504 (aux_sym_5808 g) (complexDef_327 M) (aux_sym_2561 σ u N)
def auxDef_11752 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def aux_sym_2246 : Prop := ∀ g (𝔩 : Lie g) τ (β : aux_sym_5458 g), AuxNs458 𝔩 τ → aux_sym_47 β.1 '' aux_sym_179 𝔩 τ = aux_sym_179 𝔩 τ → aux_sym_8668 (aux_sym_345 β.1) 𝔩 𝔩 ∧
  (AuxNs1940 4 β.1 1 ∨ AuxNs1940 4 β.1 (-1) → ∀ z : AuxNs196 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → aux_sym_345 β.1 * z = z * aux_sym_345 β.1)
def matrixDef_101 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def aux_sym_6164 : Prop := ∀ g (u : ℕ → AuxNs196 g ℤ), (∀ N N', 0 < N' → N ∣ N' → AuxNs1940 N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, AuxNs1940 N (u N * v) 1) → ∀ U U' : Submodule ℚ (AuxNs196 g ℚ), AuxNs339 u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ h_step_3945 : Submodule ℚ (AuxNs196 g ℚ), AuxNs339 u U h_step_3945 → AuxNs339 u U (U' ⊓ h_step_3945 : Submodule ℚ (AuxNs196 g ℚ))) ∧
    AuxNs339 u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (AuxNs196 g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (AuxNs196 g ℚ))
def aux_sym_8862 : Prop := ∀ g M ρ (x' x : aux_sym_3628 g) u (𝔩 : Lie g) τ₀ (B : Set (aux_sym_3628 g)), AuxNs4472 g M → AuxNs1714 ρ x' x u → aux_sym_5787 𝔩 τ₀ →
  x' ∈ B → auxDef_351 M B → (∀ τ' ∈ B, ∃ τ ∈ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ₀), aux_sym_2561 ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ aux_sym_472 g M, x ∈ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ ∧ auxDef_10551 ρ u B (aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀)
def aux_sym_11020 : Prop := ∀ g M 𝒯 ρ (x' x : aux_sym_3628 g) u (𝔩 h_step_24355 : Lie g) (B : Set (aux_sym_3628 g)), AuxNs5727 g M 𝒯 → AuxNs1714 ρ x' x u →
  AuxNs458 𝔩 x → AuxStruct27 (aux_sym_179 𝔩 x) x → x' ∈ B → auxDef_10551 ρ u B (aux_sym_179 𝔩 x) → AuxNs458 h_step_24355 x' → AuxNs407 M B h_step_24355 → AuxNs339 u h_step_24355 𝔩
def aux_sym_10324 : Prop := ∀ g M ρ (y' y : aux_sym_3628 g) u₀ (𝔩 : Lie g) τ₀, AuxNs4472 g M → complexDef_74 g M → AuxNs1714 ρ y' y u₀ → AuxNs458 𝔩 τ₀ →
  ∃ (h_step_24355 : Lie g) (x' x : aux_sym_3628 g) (u : ℕ → AuxNs196 g ℤ), AuxNs458 h_step_24355 x' ∧ AuxStruct27 (aux_sym_179 𝔩 τ₀) x ∧ AuxNs1714 ρ x' x u ∧ AuxNs339 u h_step_24355 𝔩 ∧
    F.aux_sym_4418 (flip (aux_sym_2561 ρ u₀ (2 * M ^ 2))) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ₀)) ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 h_step_24355 x')
def aux_sym_6541 : Prop := ∀ g M σ (τ τ' : aux_sym_3628 g) u (𝔩 : Lie g), AuxNs4472 g M → complexDef_74 g M → AuxNs1714 σ τ τ' u → AuxNs458 𝔩 τ →
  ∃ h_step_24355 : Lie g, AuxNs458 h_step_24355 τ' ∧ Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 ∧ aux_sym_5355 h_step_24355 τ' = aux_sym_5355 𝔩 τ ∧
    auxDef_10551 σ u (aux_sym_179 𝔩 τ) (aux_sym_179 h_step_24355 τ')
def aux_sym_2359 : Prop := ∀ g M σ (τ τ' : aux_sym_3628 g) u (𝔩 h_step_24355 : Lie g), AuxNs4472 g M → complexDef_74 g M → AuxNs1714 σ τ τ' u → AuxNs458 𝔩 τ →
  AuxNs458 h_step_24355 τ' → Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 → auxDef_10551 σ u (aux_sym_179 𝔩 τ) (aux_sym_179 h_step_24355 τ') → AuxNs339 u 𝔩 h_step_24355 ∧
    ∀ τ₁ ∈ aux_sym_179 𝔩 τ, ∃ τ₁' ∈ aux_sym_179 h_step_24355 τ', ∃ u₁, AuxNs1714 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : aux_sym_5458 g,
      AuxNs1940 4 γ.1 1 ∧ aux_sym_47 γ.1 '' aux_sym_179 h_step_24355 τ' = aux_sym_179 h_step_24355 τ' ∧ AuxNs1940 N (u₁ N) (γ.1 * u N)
def AuxNs4347 : Prop := ∀ g σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → aux_sym_3590 τ → aux_sym_3590 τ'
def auxDef_12731 : Prop := auxDef_1590 → aux_sym_122 → aux_sym_1764 → aux_sym_10759 → AuxNs5713 → AuxNs5361 → auxDef_6035 → auxDef_6878 → AuxNs195 → aux_sym_6164 → aux_sym_6541 → aux_sym_2359 → AuxNs4347 → finrankDef_51

end aux_sym_9078
