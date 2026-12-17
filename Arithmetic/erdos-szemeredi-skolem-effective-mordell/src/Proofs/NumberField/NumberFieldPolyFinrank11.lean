import Proofs.Polynomial.PolyComplexEventually7

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

def polyComplexDef_13 : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, expPolySum_2 β Q m = 0) → ∀ i, Q i = 0

def polyComplexSumDef : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ auxDef_11405 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def numberFieldPolyFinrankDef_43 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < skolemPeriod_2 k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        ringHomComplexNormDef_2 (B k H) D ∧ (∀ i, ringHomComplexNormDef_2 (B k H) (β i)) ∧
        (∀ i j, ringHomComplexNormDef_2 (B k H) ((Q i).coeff j)) ∧
        IsClassFormInternal u (skolemPeriod_2 k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def computableDef_197 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ numberFieldPolyFinrankDef_43 B

def polyComplexSumDef_7 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ auxDef_11405 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def auxDef_5386 : Prop :=
  polyComplexDef_13 → polyComplexSumDef → polyComplexSumDef_7

def polyComplexDef_22 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      0 < s → ¬IsOscillatingClass2 β Q →
        ∃ i, β i = (aux_sym_10675 β : ℂ) ∧ (Q i).natDegree = dominantDegree_2 β Q

def polyComplexDef_6 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      0 < s → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        1 ≤ dominantDegree_2 β Q ∧ ∃ j ∈ dominantIndices_2 β,
          β j ≠ (aux_sym_10675 β : ℂ) ∧ (Q j).natDegree = dominantDegree_2 β Q

def auxDef_5099 : Prop :=
  polyComplexSumDef_7 → polyComplexDef_22 → polyComplexDef_6 → polyComplexDef_9

def computableDef_24 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ polyComplexDef_7 N

def computableDef_26 : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ polyComplexDef_15 N W

def polyComplexDef_10 (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      dominantCount_2 β Q = 6 → ¬IsCriticalClassInternal 7 β Q → ¬IsStableClass2 β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (skolemPeriod_2 k * m + r) < 0

def computableDef_176 : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ polyComplexDef_10 fun N k H => N' (N, k, H)

def auxDef_11706 : Prop :=
  polyComplexDef_9 → computableDef_24 → computableDef_26 → computableDef_176 →
    ClassDichotomyEffectiveInternal fun _ β Q => IsTameClassInternal β Q

def listDef_73 : Prop :=
  ∀ a init : List ℤ, IsRecListInternal a init →
    IsRecurrenceInternal a.length (listDef_12 a init) (fun i => a.get i) (aux_sym_9754 a init)

def polyComplexDef_12 : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, ClassDichotomyEffectiveInternal P →
    PositivityDecisionOnInternal P ∧ UltimatePositivityDecisionOnInternal P

end aux_sym_5167.AuxNs191.AuxNs80
