import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs392

def MatrixLinearNs108 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def IsAbsPropPred (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def artin_galois_eq_lem_56 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def matrix_linear_eq_lem_60 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α
def logExpDef_8 (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def ConvexMeasureNs326 (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * logExpDef_8 m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def IsSumExistsPred142 : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → matrix_linear_eq_lem_60 p m T ≠ 0 ∧ matrix_linear_eq_lem_60 p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (IsAbsPropPred p α : ℝ≥0∞) * artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α = ENNReal.ofReal μ * matrix_linear_eq_lem_60 p m T

def IsSumLePred100 : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < IsAbsPropPred p α then artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p α else 0) ≤ m * artin_galois_eq_lem_56 p m T ^ g * matrix_linear_eq_lem_60 p m T

def IsSumLePred54 : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < IsAbsPropPred p x.2.2 then artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * logExpDef_8 m D i T) * matrix_linear_eq_lem_60 p m T

abbrev MatrixLinearStruct354 (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + IsAbsPropPred p x.2.1 + IsAbsPropPred p x.2.2 ≤ N * p ^ m}
abbrev AbelianHeightsNs112 (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + IsAbsPropPred p x.2.1 < (D + i) * p ^ m}
abbrev ArtinGaloisNs2818 (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < IsAbsPropPred p x.2.1}

def IsSumLePred48 : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → ConvexMeasureNs326 q m D i N T →
  q * (∑' x : AbelianHeightsNs112 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) +
      ∑' x : ArtinGaloisNs2818 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2)) <
    ∑' x : MatrixLinearStruct354 p m N, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2)

def IsLogLePred48 : Prop := ∀ h t : ℕ, 5 ≤ t →
  ConvexMeasureNs326 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def IsCoreArithmeticEqPred974 : Prop := IsSumLePred100 → IsSumLePred54
def IsCoreArithmeticEqPred808 : Prop := IsSumExistsPred142 → IsSumLePred54 → IsSumLePred48

end Arithmetic2.WittSubspaceNs392
