module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal
public import Proofs.PolynomialRings.PolynomialRingsNs910PrimeDvdPred10

@[expose] public section

namespace Corollaries.PolynomialRingsNs910

open AbcStatement Real Filter Topology Polynomial

def IsCoprimeSeparableCoeffExistsPred4 : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * coeffNatDegSumDef_18 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)

open Classical in
noncomputable def cardDef_116 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def IsSeparableAbsExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(cardDef_116 f X : ℝ) - polynomialRingsDef_606 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def IsPrimeCoprimeExistsPred12 (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def IsPrimeSeparableAbsEqPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → IsPrimeCoprimeExistsPred12 f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def IsLinearRecurrenceEqPred198 : Prop := IsCoprimeSeparableCoeffExistsPred4 → IsCoprimeSeparableNatDegExistsPred

def IsLinearRecurrenceEqPred22 : Prop := IsCoprimeSeparableCoeffExistsPred4 → IsSeparableAbsExistsPred2

def IsLinearRecurrenceEqPred102 : Prop := IsCoprimeSeparableCoeffExistsPred4 → IsPrimeSeparableAbsEqPred

def IsLinearRecurrenceExistsPred28 (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def IsSeparableExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (IsLinearRecurrenceExistsPred28 f X m₁ ∧ IsLinearRecurrenceExistsPred28 f X m₂ ∧ IsLinearRecurrenceExistsPred28 f X m₃)

def IsLinearRecurrenceEqPred208 : Prop := IsCoprimeSeparableCoeffExistsPred4 → IsSeparableExistsPred

open Classical in
noncomputable def cardDef_64 (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => IsLinearRecurrenceExistsPred28 f X m).card

def IsSeparableExistsPred10 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (cardDef_64 f X : ℝ) ≤ C * X ^ (1 - η)

def IsLinearRecurrenceEqPred170 : Prop := IsSeparableExistsPred → IsSeparableExistsPred10

open Classical in
noncomputable def cardDef_46 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => IsLinearRecurrenceExistsPred28 f X m).card

def IsSeparableExistsPred18 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (cardDef_46 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def IsLinearRecurrenceEqPred10 : Prop := IsSeparableExistsPred10 → IsSeparableExistsPred18

def IsSeparableExistsPred16 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (cardDef_90 f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def IsCardAbsLePred22 : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (cardDef_90 f q : ℝ) * X / q| ≤ cardDef_90 f q

def IsSeparableAbsSumExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * cardDef_90 f (d ^ 2) / (d : ℝ) ^ 2 -
        polynomialRingsDef_606 f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def CombinatoricsGraphNs954 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def IsLinearRecurrenceEqPred82 : Prop :=
  IsSeparableExistsPred16 → IsCardAbsLePred22 → IsSeparableExistsPred18 → IsSeparableAbsSumExistsPred → CombinatoricsGraphNs954 →
    IsSeparableAbsExistsPred2

open Classical in
def IsLogPrimeCoprimeLePred : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def IsLogSqrtPrimeExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def IsLinearRecurrenceEqPred174 : Prop := IsLogPrimeCoprimeLePred → IsLogSqrtPrimeExistsPred

open Classical in
noncomputable def logPrimeSumDef_8 (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def IsLogPrimeSeparableExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      logPrimeSumDef_8 (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def IsLinearRecurrenceEqPred206 : Prop := IsLogSqrtPrimeExistsPred → IsSeparableExistsPred18 → IsLogPrimeSeparableExistsPred2

open Classical in
def IsPrimeCoprimeSeparableExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → IsPrimeCoprimeExistsPred12 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (primeProdDef 2 z) : ℝ) ≤
      (((Finset.range (primeProdDef 2 z)).filter fun a : ℕ => a.Coprime (primeProdDef 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def IsPrimeSeparableExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → IsPrimeCoprimeExistsPred12 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        logPrimeSumDef_8 (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def IsLinearRecurrenceEqPred240 : Prop := IsPrimeCoprimeSeparableExistsPred → IsPrimeSeparableExistsPred

def IsLinearRecurrenceEqPred104 : Prop :=
  IsLogPrimeSeparableExistsPred2 → IsPrimeSeparableExistsPred → IsPrimeSeparableAbsEqPred

theorem linear_recurrence_prop_lem_50 (hC : IsLinearRecurrenceEqPred208)
    (hD : IsLinearRecurrenceEqPred170) (hL : IsLinearRecurrenceEqPred10) (hR : IsSeparableExistsPred16)
    (hK : IsCardAbsLePred22) (hP : IsSeparableAbsSumExistsPred) (hT : CombinatoricsGraphNs954)
    (hA : IsLinearRecurrenceEqPred82) : IsLinearRecurrenceEqPred22 :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem linear_recurrence_prop_lem_68 (hC : IsLinearRecurrenceEqPred208)
    (hD : IsLinearRecurrenceEqPred170) (hL : IsLinearRecurrenceEqPred10) (h_card_hyp_78 : IsLogPrimeCoprimeLePred)
    (h_step_hyp_10188 : IsLinearRecurrenceEqPred174) (hB : IsLinearRecurrenceEqPred206) (hS : IsPrimeCoprimeSeparableExistsPred)
    (combinatoricsGraphDef_90 : IsLinearRecurrenceEqPred240) (hF : IsLinearRecurrenceEqPred104) :
    IsLinearRecurrenceEqPred102 :=
  fun hM => hF (hB (h_step_hyp_10188 h_card_hyp_78) (hL (hD (hC hM)))) (combinatoricsGraphDef_90 hS)

end Corollaries.PolynomialRingsNs910
