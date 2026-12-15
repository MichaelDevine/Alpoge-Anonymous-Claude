module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

def congr {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  (U.map ((↑) : ℤ → ℝ))ᵀ * Y * U.map ((↑) : ℤ → ℝ)

def IsMatrixDetAbsExistsPred10 : Prop :=
  ∀ (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ), Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

def MatrixLinearNs1396 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      (∀ i j, i ≤ j → congr U Y i i ≤ congr U Y j j) ∧
      (∀ i j, i < j → 2 * |congr U Y i j| ≤ congr U Y i i) ∧
      ∀ m : Fin g → ℝ, c * ∑ i, congr U Y i i * m i ^ 2 ≤ m ⬝ᵥ congr U Y *ᵥ m

def mvpolyPolyDerivDef {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def arithmeticAction {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (mvpolyPolyDerivDef γ τ)⁻¹

def matrixMatrixDef_6 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def IsMvpolyPolyEqPred136 : Prop :=
  ∀ (g : ℕ) (k : ℤ), ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ,
    ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, arithmeticAction γ τ = τ + Matrix.single 0 0 (k : ℂ)

def IsWittSubspaceExistsPred4 : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, arithmeticAction γ τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)

def IsMatrixDetExistsPred : Prop :=
  ∀ g : ℕ, ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ,
    (mvpolyPolyDerivDef γ τ).det = τ 0 0 ∧ (τ 0 0 ≠ 0 → arithmeticAction γ τ = matrixMatrixDef_6 τ)

end MatrixLinearNs1754.CoreArithmeticNs822
