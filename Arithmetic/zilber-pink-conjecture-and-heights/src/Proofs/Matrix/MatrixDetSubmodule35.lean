import Proofs.Complex.ComplexMod16

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxNs4960
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def aux_sym_8406 (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def auxDef_143 : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def aux_decl_194 : Set (Fin m → ℂ) := {z | aux_sym_8406 Q z z = 0 ∧ (aux_sym_8406 Q z (star z)).re < 0}

def aux_sym_192 (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def AuxNs2406 (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ aux_sym_192 γ '' X = X

def AuxNs326 : Prop :=
  (∀ γ ∈ Γ, AuxNs2406 Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, AuxNs2406 Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def AuxNs248 : Prop :=
  (∀ γ ∈ Γ, AuxNs2406 Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, AuxNs2406 Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure AuxNs2025 (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (aux_sym_192 γ z) = F z
  aux_sym_1741 : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, aux_sym_8406 Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def aux_sym_4531 : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, AuxNs2025 Q X Γ k F}

def matrixComplexDef_170 (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, aux_sym_8406 Q z (fun i => v i) = 0 → A *ᵥ v = 0

def aux_sym_108 (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), matrixComplexDef_170 Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • aux_sym_192 γ z

def AuxNs5216 (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (aux_sym_108 Q X 𝔨).Nonempty ∧ S = aux_decl_443 (Eqv Γ) (aux_sym_108 Q X 𝔨)

def auxDef_11364 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), auxDef_143 Q → ∀ z₀ ∈ aux_decl_194 Q, ∀ X, X = connectedComponentIn (aux_decl_194 Q) z₀ →
    ∀ Γ, AuxNs326 Q X Γ → AuxNs6434 X (aux_sym_4531 Q X Γ) (AuxNs5216 Q X Γ) (Eqv Γ) n

def matrixDef_327 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), auxDef_143 Q → ∀ z₀ ∈ aux_decl_194 Q, ∀ X, X = connectedComponentIn (aux_decl_194 Q) z₀ →
    ∀ Γ, AuxNs248 Q X Γ → AuxNs6434 X (aux_sym_4531 Q X Γ) (AuxNs5216 Q X Γ) (Eqv Γ) n

end AuxNs383.AuxNs4960
