module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40

def abelianHeightsDef_130 (m : ℕ) : ℕ := 3 * m + 7

def IsAbsNePred14 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def IsAbsNePred22 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → IsPrimeDvdPred4 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (prodDef_90 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def IsAbsNeZeroPred68 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (abelianHeightsDef_422 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def IsAbsNeZeroPred8 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C m * (abelianHeightsDef_422 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def IsAbelianHeightsNeZeroPred46 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W → abelianHeightsDef_422 W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def IsAbelianHeightsNeZeroPred86 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    faltingsHeightInt W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (abelianHeightsDef_422 W) + C m

def IsNormNeZeroPred20 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def IsProdNeZeroPred2 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (abelianHeightsDef_422 W : ℝ) ^ (1 / ((m : ℝ) + 1))

def IsDiscrFinrankAbsNeZeroPred10 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankAbsNeZeroPred4 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def IsDiscrFinrankAbsNeZeroPred (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def IsDiscrFinrankAbsNeZeroPred8 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      finrankNormSumDef W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * logTameCond W + A d m * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankAbsNeZeroPred2 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      finrankNormSumDef W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def IsPrimeSpectrumIdealNormIdealNeZeroPred2 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, minDiscOrd v W = 0) →
        ht (jInv W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def abelianHeightsDef_24 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex m)) 1 ^ 3

def abelianHeightsDef_698 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex m)) 1 ^ 7

def abelianHeightsDef_658 (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex m)) 1 ^ 7

def abelianHeightsDef_478 (K : ℕ → ℕ) (X : ℕ) : ℕ := abelianHeightsDef_658 K 0 * X ^ 7

def abelianHeightsDef_330 (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (abelianHeightsDef_130 m)) 1 + 8

def abelianHeightsDef_248 (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (abelianHeightsDef_130 m)) 1 ^ 2

def abelianHeightsDef_774 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * abelianHeightsDef_658 K 0

def abelianHeightsDef_796 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (szpiroIndex m) + 12)

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72

def abelianHeightsDef_392 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (abelianHeightsDef_130 m) + 12)

def abelianHeightsDef_710 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (abelianHeightsDef_130 m) + 15

def abelianHeightsDef_520 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := abelianHeightsDef_796 A d 0

end Corollaries
