import Proofs.NumberField.NumberFieldPolyRingHom10
import Proofs.NumberField.NumberFieldComputableCoeff

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

def IsRecurrenceInternal (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  SatisfiesIntegerRecurrence a u ∧ (recurrenceCharPoly_2 a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassFormInternal (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum_2 β Q m

def IsRecListInternal (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly_2 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def aux_sym_10675 {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices_2 {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = aux_sym_10675 β

def dominantPartInternal {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices_2 β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree_2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices_2 β).sup fun i => (Q i).natDegree

def dominantLeadInternal {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices_2 β, (Q i).coeff (dominantDegree_2 β Q) * β i ^ m).re

def dominantCount_2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices_2 β, ((Q i).natDegree + 1)

def IsStableClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPartInternal β Q x m

def IsOscillatingClass2 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLeadInternal β Q m < 0

def IsCriticalClassInternal (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPartInternal β Q x m =
      aux_sym_10675 β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClassInternal {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass2 β Q ∨ IsOscillatingClass2 β Q ∨ dominantCount_2 β Q ≤ 5 ∨ dominantCount_2 β Q = 7 ∨
    (dominantCount_2 β Q = 6 ∧ ¬IsCriticalClassInternal 7 β Q)

def ClassesSatisfyInternal (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod_2 k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassFormInternal u (skolemPeriod_2 k) r β Q → 0 < s → P s β Q

def ClassFormExistsInternal : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q

def ClassFormCountInternal : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def SignThresholdWithInternal (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod_2 k * m + r) : ℝ) * dominantPartInternal β Q m m

def SignThresholdEffectiveInternal : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWithInternal N

def polyComplexDef_7 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      IsStableClass2 β Q → ∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod_2 k * m + r)

def polyComplexDef_15 (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      IsOscillatingClass2 β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (skolemPeriod_2 k * m + r) < 0

def polyComplexDef_9 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      0 < s → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        6 ≤ dominantCount_2 β Q ∧ dominantCount_2 β Q ≠ 7

def polyComplexDef_2 (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      dominantCount_2 β Q = 6 → ¬IsCriticalClassInternal 7 β Q → ¬IsStableClass2 β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod_2 k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod_2 k * m + r) < 0

def ClassDichotomyWithInternal (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod_2 k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod_2 k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod_2 k * m + r) < 0)

def ClassDichotomyEffectiveInternal (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWithInternal P N N'

def PositivityDecisionOnInternal (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecListInternal a init →
    ClassesSatisfyInternal P a.length (aux_sym_9754 a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m)

def UltimatePositivityDecisionOnInternal (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecListInternal a init →
    ClassesSatisfyInternal P a.length (aux_sym_9754 a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ aux_sym_9754 a init m)

def PositivityStableOrOscillatingInternal : Prop :=
  ClassDichotomyEffectiveInternal (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
    PositivityDecisionOnInternal (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q) ∧
      UltimatePositivityDecisionOnInternal (fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q)

def PositivitySimpleDominantInternal : Prop :=
  PositivityDecisionOnInternal (fun _ β Q => dominantDegree_2 β Q = 0) ∧
    UltimatePositivityDecisionOnInternal (fun _ β Q => dominantDegree_2 β Q = 0)

def PositivityTameInternal : Prop :=
  ClassDichotomyEffectiveInternal (fun _ β Q => IsTameClassInternal β Q) ∧
    PositivityDecisionOnInternal (fun _ β Q => IsTameClassInternal β Q) ∧
      UltimatePositivityDecisionOnInternal (fun _ β Q => IsTameClassInternal β Q)

def PositivityOrderFiveInternal : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecListInternal a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ aux_sym_9754 a init m)

end aux_sym_5167.AuxNs191.AuxNs80
