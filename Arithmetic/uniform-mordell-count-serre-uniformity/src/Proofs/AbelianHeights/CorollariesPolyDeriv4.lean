module
public import Proofs.AbelianHeights.CorollariesPrimeStruct88

@[expose] public section

namespace Corollaries

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

noncomputable def polyDerivDef_4 {L : Type} [Field L] (r : RatFunc L) : RatFunc L :=
  (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num) *
        algebraMap L[X] (RatFunc L) r.denom -
      algebraMap L[X] (RatFunc L) r.num *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)) /
    algebraMap L[X] (RatFunc L) r.denom ^ 2

noncomputable def abelianHeightsDef_666 {L : Type} [Field L] (A B : L) : RatFunc L :=
  RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B

noncomputable def abelianHeightsDef_136 {L : Type} [Field L] (A B : L) (h : RatFunc L) : RatFunc L :=
  abelianHeightsDef_666 A B * polyDerivDef_4 h + (3 * RatFunc.X ^ 2 + RatFunc.C A) / 2 * h

def sumDef_382 {R : Type} [CommRing R] (A : R) (p : ℕ) (x : ℕ → R) : R :=
  A - 5 * ∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)

def sumDef_136 {R : Type} [CommRing R] (A B : R) (p : ℕ) (x : ℕ → R) : R :=
  B - 7 * ∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)

noncomputable def sumDef_472 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  RatFunc.X + ∑ k ∈ Finset.Ico 1 p,
    (RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) +
      2 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 2)

def IsAbelianHeightsEqPred914 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : Prop :=
  abelianHeightsDef_666 A B * polyDerivDef_4 (sumDef_472 A B p x) ^ 2 =
    sumDef_472 A B p x ^ 3 + RatFunc.C (sumDef_382 A p x) * sumDef_472 A B p x +
      RatFunc.C (sumDef_136 A B p x)

def PrimeStruct34 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ) (T : W.toAffine.Point),
    W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 → W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      IsAbelianHeightsEqPred914 W.a₄ W.a₆ p (fun k => (k • T).xRep 0)

def DerivStruct4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧),
    IsAbelianHeightsEqPred914 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) →
      ∃ h : RatFunc (LaurentSeries K),
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (sumDef_382 A p x))) *
              sumDef_472 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
            RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (sumDef_136 A B p x)))) /
          (2 * (sumDef_472 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                  (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (sumDef_382 A p x)) *
                  sumDef_472 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (sumDef_136 A B p x)))) =
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A)) * RatFunc.X +
              RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B))) /
            (2 * abelianHeightsDef_666 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B)) +
          abelianHeightsDef_136 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) h

def AbelianHeightsStruct116 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B a b : L) (h : RatFunc L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    RatFunc.C a + RatFunc.C b * RatFunc.X = abelianHeightsDef_136 A B h → a = 0 ∧ b = 0

def PolyDerivStruct6 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B α β : L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ (a b : L) (U : L[X]),
      Polynomial.C α * Polynomial.X + Polynomial.C β =
          2 * (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.derivative U) -
            U * (3 * Polynomial.X ^ 2 + Polynomial.C A) ∧
        2 * (4 * A ^ 3 + 27 * B ^ 2) * b = 3 * (2 * A * β - 3 * B * α)

def AbelianHeightsStruct218 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B e : L),
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.X - RatFunc.C e + abelianHeightsDef_136 A B (-2 / (RatFunc.X - RatFunc.C e))

def PolyDerivStruct4 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B A' B' : L) (I : RatFunc L) (U : L[X]),
    abelianHeightsDef_666 A B * polyDerivDef_4 I ^ 2 = I ^ 3 + RatFunc.C A' * I + RatFunc.C B' →
    polyDerivDef_4 I ≠ 0 →
      abelianHeightsDef_136 A B
          (Polynomial.aeval I U / (I ^ 3 + RatFunc.C A' * I + RatFunc.C B') * polyDerivDef_4 I) =
        Polynomial.aeval I (Polynomial.derivative U) -
          Polynomial.aeval I U * (3 * I ^ 2 + RatFunc.C A') /
            (2 * (I ^ 3 + RatFunc.C A' * I + RatFunc.C B'))

def IsAbelianHeightsEqPred938 : Prop :=
  PrimeStruct72 → PrimeStruct88 → PrimeProdStruct6 → PrimeStruct34 →
    DerivStruct4 → AbelianHeightsStruct116 → PolyDerivStruct6 → AbelianHeightsStruct218 →
      PolyDerivStruct4 → PrimeStruct76

end Corollaries
