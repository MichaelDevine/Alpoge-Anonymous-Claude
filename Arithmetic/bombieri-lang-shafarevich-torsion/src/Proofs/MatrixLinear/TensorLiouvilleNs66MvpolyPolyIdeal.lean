import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66

noncomputable section

open MvPolynomial

abbrev MvpolyPolyIdealStruct156 (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) PolynomialRingsNs360.AlgebraicNumbers

def MatrixLinearNs838 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def IsIdealAbsIdealNeZeroPred {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ MatrixLinearNs838 p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def IsMvpolyPolyAbsExistsPred8 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → PolynomialRingsNs360.AlgebraicNumbers, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap PolynomialRingsNs360.AlgebraicNumbers ℂ (Q v)}

def matrixLinearDef_100 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def idealProdDef {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def IsMvpolyPolyIdealEqPred10 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (MvpolyPolyIdealStruct156 n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def IsIdealIdealExistsPred4 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), PolynomialRingsNs360.IsCM c → ∃ P ∈ IsMvpolyPolyAbsExistsPred8 p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ IsMvpolyPolyAbsExistsPred8 p, ¬ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ IsMvpolyPolyAbsExistsPred8 p, idealProdDef a P ≠ 1

def IsIdealIdealExistsPred {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ IsMvpolyPolyAbsExistsPred8 p, idealProdDef a P = c

def IsIdealAbsIdealExistsPred10 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ MatrixLinearNs838 p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred180 (matrixLinearDef_100 P) i i' ∧ PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred180 (matrixLinearDef_100 P) i₂ i₂'}

def IsIdealAbsIdealExistsPred2 {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ IsIdealAbsIdealNeZeroPred p ∧ (∃ i i' : Fin n, PolynomialRingsNs360.IsMvpolyPolyIdealExistsPred180 (matrixLinearDef_100 P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ idealProdDef a P = 1}

def IsLinIndepAbsIdealExistsPred {n k : ℕ} (p : Ideal (MvpolyPolyIdealStruct156 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ IsIdealAbsIdealNeZeroPred p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    idealProdDef a P = 1 ∧ idealProdDef a' P = 1}

def CoreArithmeticNs3660 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → IsIdealIdealExistsPred4 p → (IsIdealAbsIdealExistsPred10 p).Finite

def MatrixLinearNs1060 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → IsIdealIdealExistsPred4 p → (IsIdealAbsIdealExistsPred2 p).Finite

def SchemesCurvesNs400 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ IsMvpolyPolyAbsExistsPred8 p, idealProdDef a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ IsIdealIdealExistsPred p a) → (IsLinIndepAbsIdealExistsPred p).Finite

def IsIdealExistsPred26 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ IsMvpolyPolyAbsExistsPred8 p, idealProdDef a P ≠ 1) → (IsLinIndepAbsIdealExistsPred p).Finite

def IsIdealLePred2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n k : ℕ) (p : Ideal (MvpolyPolyIdealStruct156 n k)), IsMvpolyPolyIdealEqPred10 p → IsIdealIdealExistsPred4 p → (IsLinIndepAbsIdealExistsPred p).Finite →
      (IsIdealAbsIdealExistsPred10 p ∪ IsIdealAbsIdealExistsPred2 p ∪ IsLinIndepAbsIdealExistsPred p).Finite

end

end TensorLiouvilleNs66
