import Proofs.CoreArithmetic.ConvexMeasureNs1588Closed2

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.ConvexMeasureNs1588
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def matrix_linear_eq_lem_10708 (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def IsMatrixLinearExistsPred2 : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def cone_2 : Set (Fin m → ℂ) := {z | matrix_linear_eq_lem_10708 Q z z = 0 ∧ (matrix_linear_eq_lem_10708 Q z (star z)).re < 0}

def matrix_linear_eq_lem_120 (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def CoreArithmeticNs1370 (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ matrix_linear_eq_lem_120 γ '' X = X

def SchemesCurvesGaloisNs : Prop :=
  (∀ γ ∈ Γ, CoreArithmeticNs1370 Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, CoreArithmeticNs1370 Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def CoreArithmeticNs122 : Prop :=
  (∀ γ ∈ Γ, CoreArithmeticNs1370 Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, CoreArithmeticNs1370 Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure IsForm (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (matrix_linear_eq_lem_120 γ z) = F z
  abelian_heights_le_lem_190 : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, matrix_linear_eq_lem_10708 Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def forms : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, IsForm Q X Γ k F}

def IsMatrixMatrixEqZeroPred4 (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, matrix_linear_eq_lem_10708 Q z (fun i => v i) = 0 → A *ᵥ v = 0

def IsAbsExistsPred6 (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), IsMatrixMatrixEqZeroPred4 Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • matrix_linear_eq_lem_120 γ z

def WittSubspaceNs904 (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (IsAbsExistsPred6 Q X 𝔨).Nonempty ∧ S = IsAbsExistsPred14 (Eqv Γ) (IsAbsExistsPred6 Q X 𝔨)

def ZilberPink : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), IsMatrixLinearExistsPred2 Q → ∀ z₀ ∈ cone_2 Q, ∀ X, X = connectedComponentIn (cone_2 Q) z₀ →
    ∀ Γ, SchemesCurvesGaloisNs Q X Γ → ZilberPinkHolds X (forms Q X Γ) (WittSubspaceNs904 Q X Γ) (Eqv Γ) n

def IsMatrixMemPred14 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), IsMatrixLinearExistsPred2 Q → ∀ z₀ ∈ cone_2 Q, ∀ X, X = connectedComponentIn (cone_2 Q) z₀ →
    ∀ Γ, CoreArithmeticNs122 Q X Γ → ZilberPinkHolds X (forms Q X Γ) (WittSubspaceNs904 Q X Γ) (Eqv Γ) n

end CoreArithmeticNs192.ConvexMeasureNs1588
