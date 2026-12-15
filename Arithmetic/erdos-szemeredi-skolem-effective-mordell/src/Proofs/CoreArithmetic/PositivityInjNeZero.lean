import Proofs.CoreArithmetic.PositivityRecurrence

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

def IsInjNeZeroPred4 : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, expPolySum β Q m = 0) → ∀ i, Q i = 0

def IsNatDegSumExistsPred : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ IsWittSubspaceNeZeroPred44 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def IsFinrankCoeffExistsPred8 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < skolemPeriod k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        IsNormLePred10 (B k H) D ∧ (∀ i, IsNormLePred10 (B k H) (β i)) ∧
        (∀ i j, IsNormLePred10 (B k H) ((Q i).coeff j)) ∧
        IsClassForm u (skolemPeriod k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def IsComputableExistsPred228 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ IsFinrankCoeffExistsPred8 B

def IsNatDegSumExistsPred2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ IsWittSubspaceNeZeroPred44 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def IsCoreArithmeticEqPred1128 : Prop :=
  IsInjNeZeroPred4 → IsNatDegSumExistsPred → IsNatDegSumExistsPred2

def IsNatDegExistsPred26 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ¬IsOscillatingClass β Q →
        ∃ i, β i = (dominantModulus β : ℂ) ∧ (Q i).natDegree = dominantDegree β Q

def IsNatDegExistsPred4 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      0 < s → ¬IsStableClass β Q → ¬IsOscillatingClass β Q →
        1 ≤ dominantDegree β Q ∧ ∃ j ∈ dominantIndices β,
          β j ≠ (dominantModulus β : ℂ) ∧ (Q j).natDegree = dominantDegree β Q

def IsCoreArithmeticEqPred1068 : Prop :=
  IsNatDegSumExistsPred2 → IsNatDegExistsPred26 → IsNatDegExistsPred4 → IsCoreArithmeticNePred8

def IsComputableExistsPred24 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ IsCoreArithmeticLePred106 N

def IsComputableExistsPred28 : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ IsCoreArithmeticExistsPred362 N W

def IsCoreArithmeticExistsPred228 (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      dominantCount β Q = 6 → ¬IsCriticalClass 7 β Q → ¬IsStableClass β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (skolemPeriod k * m + r) < 0

def IsComputableExistsPred208 : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ IsCoreArithmeticExistsPred228 fun N k H => N' (N, k, H)

def IsCoreArithmeticEqPred2488 : Prop :=
  IsCoreArithmeticNePred8 → IsComputableExistsPred24 → IsComputableExistsPred28 → IsComputableExistsPred208 →
    ClassDichotomyEffective fun _ β Q => IsTameClass β Q

def IsCoreArithmeticEqPred2154 : Prop :=
  ∀ a init : List ℤ, IsRecList a init →
    IsRecurrence a.length (linearRecurrenceDef_10 a init) (fun i => a.get i) (listRecurrence a init)

def IsCoreArithmeticEqPred1622 : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, ClassDichotomyEffective P →
    PositivityDecisionOn P ∧ UltimatePositivityDecisionOn P

end Arithmetic2.Roth.Positivity
