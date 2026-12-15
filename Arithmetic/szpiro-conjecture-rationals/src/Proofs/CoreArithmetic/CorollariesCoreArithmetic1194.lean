module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.AbelianHeights.CorollariesSzpiroIndex

@[expose] public section

namespace Corollaries

open AbcStatement Real

def coreArithmeticDef_1194 (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def coreArithmeticDef_2054 (K : ℕ → ℕ) : ℕ → ℕ := coreArithmeticDef_1194 abelianHeightsDef_590 abelianHeightsDef_696 (abelianHeightsDef_658 K)

def IsCoreArithmeticEqPred180 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbelianHeightsExistsPred100 (coreArithmeticDef_2054 K)

def IsCoreArithmeticEqPred876 : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), AbelianHeightsNs170 → LinearRecurrenceNs114 → IsAbelianHeightsNeZeroPred66 → IsAbelianHeightsExistsPred198 c →
    IsAbelianHeightsExistsPred232 → IsAbelianHeightsLePred104 P → IsAbelianHeightsLePred80 → IsAbsNeZeroPred68 S →
      IsAbelianHeightsExistsPred100 (coreArithmeticDef_1194 c P S)

def IsComputableEqPred88 : Prop :=
  Computable coreArithmeticDef_444 ∧ Computable abelianHeightsDef_696 ∧ Computable abelianHeightsDef_356 ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (coreArithmeticDef_2054 K)

end Corollaries
