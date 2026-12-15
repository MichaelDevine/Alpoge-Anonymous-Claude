module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def Siegel (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev CoreArithmeticNs3768 (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def matrixDef_362 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def matrixDef_668 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) : ℂ :=
  matrixDef_362 M τ 0 c

abbrev matrixDef_580 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def matrixDef_632 (p : matrixDef_580 g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def matrixDef_464 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M)
    (p : matrixDef_580 g) : ℂ :=
  deriv (fun t : ℂ => matrixDef_668 M (τ + t • matrixDef_632 p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (matrixDef_580 g) → CoreArithmeticNs3768 g M

def matrixDetMatrixDef_8 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (matrixDef_580 g) =>
    t.elim (matrixDef_668 M τ (f s)) fun p => matrixDef_464 M τ (f s) p).det

def abelianHeightsDef_282 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def IsAbelianHeightsExistsPred10 {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def abelianHeightsDef_280 (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end Arithmetic2.AbelianHeights
