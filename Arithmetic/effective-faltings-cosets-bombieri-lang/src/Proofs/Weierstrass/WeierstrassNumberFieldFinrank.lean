module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

def szpiroIndex_2 (m : ℕ) : ℕ := 36 * m + 40

def aux_sym_1522 (m : ℕ) : ℕ := 3 * m + 7

def auxDef_6502 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def auxDef_11175 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → aux_sym_1463 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (prodDef_40 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrassDef_64 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (aux_sym_5228 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrassDef_11 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    (|W.Δ| : ℝ) ≤ C m * (aux_sym_5228 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrassDef_28 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W → aux_sym_5228 W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def weierstrassLogDef_10 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    faltingsHeightIntInternal W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (aux_sym_5228 W) + C m

def weierstrassComplexNormDef_7 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def weierstrassProdDef (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (aux_sym_5228 W : ℝ) ^ (1 / ((m : ℝ) + 1))

def weierstrassNumberFieldFinrankDef_76 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W + A d m * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_51 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (aux_sym_4971 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W + A d m * (1 + log |(discr F : ℝ)|)

def SzpiroFieldSharpWithInternal (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc_2 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWithInternal (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (aux_sym_4971 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C d m

def weierstrassNumberFieldFinrankDef_21 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeightInternal W ≤
        (6 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W + A d m * (1 + log |(discr F : ℝ)|)

def GeneralisedSzpiroFieldSharpWithInternal (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeightInternal W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C d m

def weierstrassNumberFieldFinrankDef_75 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      weierstrassFinrankRingHomDef W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * logTameCond_2 W + A d m * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_30 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      weierstrassFinrankRingHomDef W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (logTameCond_2 W + log |(discr F : ℝ)| / d) + C d m

def weierstrassNumberFieldFinrankDef_45 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, aux_sym_708 v W = 0) →
        ht (aux_sym_4971 W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def auxDef_357 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex_2 m)) 1 ^ 3

def auxDef_11543 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (szpiroIndex_2 m)) 1 ^ 7

def auxDef_10742 (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_2 m)) 1 ^ 7

def auxDef_7705 (K : ℕ → ℕ) (X : ℕ) : ℕ := auxDef_10742 K 0 * X ^ 7

def auxDef_4914 (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (aux_sym_1522 m)) 1 + 8

def auxDef_3665 (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (aux_sym_1522 m)) 1 ^ 2

def auxDef_12858 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * auxDef_10742 K 0

def auxDef_13226 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (szpiroIndex_2 m) + 12)

def szpiroFieldSharpConst_2 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex_2 m) + 72

def auxDef_5952 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (aux_sym_1522 m) + 12)

def auxDef_11739 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (aux_sym_1522 m) + 15

def auxDef_8322 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := auxDef_13226 A d 0

end AuxNs3019
