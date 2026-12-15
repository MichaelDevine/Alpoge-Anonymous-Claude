module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def polyDef_136 {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def mvpolyPolyDef_92 (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def CoreArithmeticStruct506 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), formHeight (polyDef_136 k α) ≤ k * formHeight ![α]

def PolyNatDegSumStruct : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (polyDef_136 k α j) * (mvpolyPolyDef_92 k P j : ℂ)

def IsPolyNatDegNeZeroPred : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      absDef_380 (mvpolyPolyDef_92 k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def IsPolyNatDegNormEqZeroPred : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def FinrankExpNormStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α])

def IsPolyExpNatDegNeZeroPred : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def coreArithmeticDef_1740 (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end Arithmetic2.Roth.Subspace2
