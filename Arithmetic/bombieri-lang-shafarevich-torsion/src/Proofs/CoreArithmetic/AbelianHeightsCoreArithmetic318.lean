module
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixDerivInj
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists
public import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic2114
public import Proofs.CoreArithmetic.CoreArithmeticNs1230ExpAbsSum
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExistsPart3
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred238
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex CoreArithmeticNs3868

def coreArithmeticDef_318 (g : ℕ) : ℕ :=
  CoreArithmeticNs1230.core_arithmetic_le_lem_1038 g (coreArithmeticDef_764 g)

def IsCoreArithmeticLePred136 : Prop :=
  ∀ g M : ℕ, coreArithmeticDef_318 g ≤ M → IsMatrixExistsPred88 g (coreArithmeticDef_764 g) M

def IsCoreArithmeticLePred230 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → IsContMatrixAbsExistsPred g N (2 * N)

def IsCoreArithmeticEqPred1154 : Prop :=
  ∀ g : ℕ, IsMatrixDetLtPred4 g 12

def IsCoreArithmeticLePred288 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, CoreArithmeticNs1230.core_arithmetic_le_lem_1038 g c ≤ M →
    IsMatrixExistsPred88 g c M

def IsMatrixExistsPred144 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∀ M : ℕ, 0 < M → 2 * N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ → ∃ ε : CoreArithmeticNs3768 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
          matrixDef_362 M (matrixMatrixDef_20 γ τ) ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z) c =
            s * Complex.exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
              (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * matrixDef_362 M τ z c

def IsCoreArithmeticEqPred576 : Prop :=
  IsMatrixExistsPred144 → IsCoreArithmeticLePred230

def IsMatrixDetLtPred : Prop :=
  ∀ g M : ℕ, 0 < M → 6 ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * matrixDef_362 M τ z c) →
            IsUnit (matrixMatrixDef_60 γ τ).det ∧ A = (matrixMatrixDef_60 γ τ)⁻¹ᵀ

def IsCoreArithmeticEqPred492 : Prop :=
  IsMatrixExistsPred188 → IsMatrixNeZeroPred4 → IsMatrixDetLtPred

def IsMatrixDetExistsPred78 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    CoreArithmeticNs3394 4 γ → ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsMatrixPropPred14 γ τ s ∧ s ^ 2 = (matrixMatrixDef_60 γ τ).det

def IsCoreArithmeticEqPred802 : Prop :=
  IsMatrixDetExistsPred48 → IsMatrixMemPred16 → IsMatrixAbsMemPred →
    IsMatrixDetExistsPred26 → IsMatrixDetExistsPred10 →
      IsMatrixDetExistsPred44 → IsMatrixDetExistsPred78

def IsMatrixDetMemPred : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    CoreArithmeticNs3394 4 γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      sumMatrixDef_6 (matrixMatrixDef_20 γ τ) 0 0 ((matrixMatrixDef_60 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
        (matrixMatrixDef_60 γ τ).det *
          Complex.exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
            (matrixMatrixDef_60 γ τ)⁻¹ᵀ) *ᵥ z)) *
          sumMatrixDef_6 τ 0 0 z ^ 2

def IsCoreArithmeticEqPred1242 : Prop :=
  IsMatrixDetExistsPred48 → IsMatrixDetExistsPred78 → IsMatrixDetMemPred

def IsMatrixDetLtPred2 : Prop :=
  IsMatrixDetLtPred → IsMatrixDetMemPred →
    ∀ g M : ℕ, 0 < M → 12 ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        CoreArithmeticNs3394 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
            (∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c =
              h z * matrixDef_362 M τ z c) →
              h 0 ^ 2 = (matrixMatrixDef_60 γ τ).det

end Arithmetic2.AbelianHeights
