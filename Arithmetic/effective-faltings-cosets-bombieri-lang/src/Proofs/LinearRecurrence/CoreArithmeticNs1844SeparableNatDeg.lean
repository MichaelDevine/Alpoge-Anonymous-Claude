module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmetic1702
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries Polynomial

def IsSeparableNatDegAbsExistsPred6 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      (primeProdDef_10 S (f.eval m).natAbs : ℝ) ≤ C * |(m : ℝ)| ^ (1 + ε)

def CoreArithmeticNs296 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → naturalRadical k * primeProdDef_10 S k ≤ (∏ p ∈ S with p.Prime, p) * k

def IsNatDegAbsExistsPred : Prop :=
  ∀ f : ℤ[X], ∃ C : ℝ, ∀ m : ℤ, m ≠ 0 → |((f.eval m : ℤ) : ℝ)| ≤ C * |(m : ℝ)| ^ f.natDegree

def IsLinearRecurrenceEqPred168 : Prop := CoreArithmeticNs296 → IsNatDegAbsExistsPred → IsSeparableNatDegAbsExistsPred8 → IsSeparableNatDegAbsExistsPred6

end Arithmetic2.CoreArithmeticNs1844
