module
public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def AuxNs1421 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev aux_sym_10374 (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def aux_sym_3667 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : aux_sym_10374 g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def matrixComplexDef_138 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) : ℂ :=
  aux_sym_3667 M τ 0 c

abbrev auxDef_8359 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def matrixComplexDef_129 (p : auxDef_8359 g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def matrixComplexDerivDef_16 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M)
    (p : auxDef_8359 g) : ℂ :=
  deriv (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (auxDef_8359 g) → aux_sym_10374 g M

def auxDef_8630 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (auxDef_8359 g) =>
    t.elim (matrixComplexDef_138 M τ (f s)) fun p => matrixComplexDerivDef_16 M τ (f s) p).det

def auxDef_4242 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def ringHomComplexDef_4 {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def numberFieldFinrankDef_41 (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end aux_sym_5167.aux_sym_6953
