module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

variable {g : ℕ}

def matrixMatrixDef_60 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def matrixMatrixDef_20 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (matrixMatrixDef_60 γ τ)⁻¹

def CoreArithmeticNs3394 {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def IsMatrixMatrixExistsPred16 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ matrixDef_668 M τ' = κ • matrixDef_668 M τ

def IsMvpolyPolyMatrixMemPred (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, Siegel σ → IsMatrixMatrixExistsPred16 M σ (matrixMatrixDef_20 γ σ)

variable (g) in
def mvpolyPolyMatrixDef_18 (M : ℕ) :
    MvPolynomial (CoreArithmeticNs3768 g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ) :=
  aeval fun c p => p.1 * matrixDef_668 M p.2.1 c

variable (g) in
def mvpolyPolyIdealDef_90 (M : ℕ) : Ideal (MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :=
  RingHom.ker (mvpolyPolyMatrixDef_18 g M)

variable (g) in
abbrev mvpolyPolyDef_200 (M : ℕ) := MvPolynomial (CoreArithmeticNs3768 g M) ℂ ⧸ mvpolyPolyIdealDef_90 g M

def polynomialRingsDef_1192 (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    CoreArithmeticNs3768 g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def IsPolynomialRingsPropPred56
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def mvpolyPolyDef_1362 (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (CoreArithmeticNs3768 g M) ℂ :=
  ∏ v, X (polynomialRingsDef_1192 M (s v))

end Arithmetic2.AbelianHeights

