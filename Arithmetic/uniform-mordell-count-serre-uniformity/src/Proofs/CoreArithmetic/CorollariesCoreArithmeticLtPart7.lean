module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def IsCoreArithmeticLtPred88 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.1 * x.2.2 = m ∧ x.2.1 < x.2.2

noncomputable def coreArithmeticDef_2598 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

def IsPolyPrimeNatDegExistsPred2 : Prop :=
  ∀ l : ℕ, l.Prime → ∃ F : Polynomial ℤ, F.natDegree = 2 * l ∧ F.leadingCoeff = -1 ∧
    F.map (Int.castRingHom (ZMod l)) = -(Polynomial.X ^ l - Polynomial.X) ^ 2 ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ IsCoreArithmeticLtPred88 l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (discrMatrixDef τ) = ∏ x ∈ IsCoreArithmeticLtPred88 l, (discrMatrixDef τ - discrMatrixDef (pt x))

def IsPolyProdExistsPred4 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∃ F : Polynomial ℤ, IsUnit F.leadingCoeff ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ IsCoreArithmeticLtPred88 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (discrMatrixDef τ) = ∏ x ∈ IsCoreArithmeticLtPred88 m, (discrMatrixDef τ - discrMatrixDef (pt x))

def IsMatrixDetEqPred2 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), ¬ IsSquare A.det → ∀ τ : ℍ,
    (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1) → IsIntegral ℤ (discrMatrixDef τ)

def IsLogSumLePred12 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ τ : ℍ, τ ∈ ModularGroup.fd → τ.im ≤ 2 → ∀ pt : ℕ × ℕ × ℕ → ℍ,
    (∀ x ∈ IsCoreArithmeticLtPred88 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
    ∑ x ∈ IsCoreArithmeticLtPred88 m, coreArithmeticDef_2598 (pt x) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m)

end Corollaries
