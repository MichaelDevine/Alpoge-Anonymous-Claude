import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10
set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def matrixSubmoduleCardDef_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → aux_sym_270 (U : Set (Matrix ι ι ℚ)) X → aux_sym_270 (aux_sym_1099 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (matrixTraceDef_3 (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, aux_sym_10647 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def matrixSubmoduleCardDef_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → aux_sym_270 U X → aux_sym_270 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → aux_sym_270 {x | auxDef_7669 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), aux_sym_270 (U : Set (Matrix ι ι ℚ)) X → aux_sym_270 (U' : Set (Matrix ι ι ℚ)) X →
    aux_sym_270 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    aux_sym_270 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ aux_sym_270 (aux_sym_6519 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def matrixSubmoduleCardDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), aux_sym_7951 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, aux_sym_4062 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, aux_sym_4062 P *ᵥ x = x) ∧
    (∀ x y, aux_sym_165 E (aux_sym_4062 P *ᵥ x) y = aux_sym_165 E x (aux_sym_4062 P *ᵥ y)) ∧ P ∈ aux_decl_845 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def auxDef_844 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), aux_sym_4578 E J θ → AuxNs188 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  aux_sym_6649 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → AuxNs181 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * aux_sym_3395 E * w').trace = z
def matrixTraceLinearMapDef_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), aux_sym_7951 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → aux_sym_6649 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * aux_sym_3395 E * y).trace = (xᵀ * aux_sym_3395 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (aux_sym_3395 z) = aux_sym_3395 z') ∧
    ∀ (N : ℤ) u, matrixDef_165 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (aux_sym_3395 u) = aux_sym_3395 (u + N • m)
def intermediateFieldMatrixFinrankDef : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), aux_sym_4578 E J θ → AuxNs188 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  matrixSubmoduleDef (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, matrixDef_177 J x) → aux_sym_10647 (𝔫 : Set (Matrix ι ι ℚ)) q →
  AuxNs181 E θ k (fun N u => matrixDef_165 J N u ∧ matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  aux_sym_270 (aux_decl_845 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, aux_sym_10647 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end aux_sym_2859
