module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open PowerSeries

def IsPolyCoeffNatDegIffPred4 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ p : ℕ → Polynomial ℚ, (∀ n, (p n).natDegree ≤ n) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u φ ↔ ∀ n, coeff n φ = Polynomial.aeval u (p n))

def IsPolyCoeffNatDegExistsPred12 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ → Polynomial ℚ), j₀ = 0 ∨ j₀ = 1728 → (∀ n, (p n).natDegree ≤ n) →
    (∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) →
    ∀ n, ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
        (((6 * (3 * n + 1).factorial : ℕ) : ℚ) ^ (100 * n)) • p n ∧
      ∀ i, (Q.coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)

def IsCoreArithmeticEqPred462 : Prop := IsPolyCoeffNatDegIffPred4 → IsPolyCoeffNatDegExistsPred12 → IsPolyCoeffNatDegIffPred

end Corollaries
