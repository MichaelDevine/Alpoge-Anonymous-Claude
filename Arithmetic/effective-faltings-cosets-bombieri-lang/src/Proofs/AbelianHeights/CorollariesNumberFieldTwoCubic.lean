module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

noncomputable def IsAbsIntegralLtPred (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < twoCubic W x}, (√(twoCubic W x))⁻¹

def IsAbelianHeightsEqPred336 (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def absDef_354 (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def normDef (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def finrankNormSumDef (W : WeierstrassCurve F) : ℝ :=
  (logMinDisc W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * curveArea (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def naiveCurveHeight (W : WeierstrassCurve F) : ℝ :=
  logMinDisc W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F

end NumberField

def IsAbelianHeightsExistsPred222 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    faltingsHeightInt W ≤ (1 / 2 + δ) * log (abelianHeightsDef_422 W) + C

def IsNormExistsPred98 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    c * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ)) ≤ IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def IsProdExistsPred16 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (abelianHeightsDef_422 W : ℝ) ^ δ

def IsDiscrFinrankAbsExistsPred24 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankAbsExistsPred20 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def IsDiscrFinrankAbsExistsPred14 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      finrankNormSumDef W ≤ (1 / 2 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankAbsExistsPred4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      finrankNormSumDef W ≤ (1 / 2 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def IsAbelianHeightsEqPred18 : Prop := IsAbelianHeightsExistsPred226 → IsAbelianHeightsExistsPred222 ∧ IsNormExistsPred98 ∧ IsProdExistsPred16

def IsAbelianHeightsEqPred86 : Prop := Uniform2 → IsDiscrFinrankAbsExistsPred24 ∧ IsDiscrFinrankAbsExistsPred14

def IsAbelianHeightsEqPred224 : Prop := IsCoreArithmeticExistsPred98 → IsDiscrFinrankAbsExistsPred20 ∧ IsDiscrFinrankAbsExistsPred4

def IsAbelianHeightsNeZeroPred80 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      faltingsHeightInt W ≤
        log 6 + (log K + (1 + ε) * log (36 * (abelianHeightsDef_422 W : ℝ))) / (2 * (1 - 5 * ε))

def IsAbelianHeightsEqPred364 : Prop := IsAbelianHeightsExistsPred222 → IsAbelianHeightsExistsPred226

def IsIntegrableNormNeZeroPred : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖twoCubic W x‖⁻¹

def IsAbelianHeightsNeZeroPred2 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → normDef W ^ (-(1 / 6 : ℝ)) ≤ curveArea W

def IsAbelianHeightsEqPred1062 : Prop := IsIntegrableNormNeZeroPred → IsAbelianHeightsNeZeroPred2

def IsNormExistsPred58 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    curveArea W ≤ C * normDef W ^ (-(1 / 6 : ℝ)) * (1 + log (normDef W / ‖W.Δ‖))

def IsIntegrableAbsNeZeroPred : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(twoCubic W x))⁻¹) {x : ℝ | 0 < twoCubic W x}

def IsAbsNeZeroPred42 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ IsAbsIntegralLtPred W

def IsAbelianHeightsEqPred590 : Prop := IsIntegrableAbsNeZeroPred → IsAbsNeZeroPred42

def IsSumLePred36 : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def IsNormNeZeroPred2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    normDef W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def IsAbelianHeightsEqPred300 : Prop := IsSumLePred36 → IsNormNeZeroPred2

def IsAbelianHeightsLePred80 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L →
    (1 / 2) * normDef W ^ (-(1 / 6 : ℝ)) ≤ absDef_354 L

def IsAbelianHeightsEqPred398 : Prop := IsNormNeZeroPred2 → IsAbelianHeightsLePred80

def IsAbelianHeightsExistsPred152 : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def IsAbelianHeightsEqPred280 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 W L → curveArea W = absDef_354 L

def IsAbelianHeightsEqPred652 : Prop := IsAbelianHeightsExistsPred152 → IsAbelianHeightsEqPred280

def IsAbelianHeightsExistsPred252 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, IsAbelianHeightsEqPred336 W L

def IsNormEqPred4 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * curveArea (C • W) ^ 6 = ‖W.Δ‖ * curveArea W ^ 6

def IsAbsNeZeroPred56 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    logMinDisc (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    logTameCond (W.baseChange ℚ) = log (abelianHeightsDef_422 W) ∧
    finrankNormSumDef (W.baseChange ℚ) = faltingsHeightInt W

def AbelianHeightsStruct156 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * finrankNormSumDef W ≤ naiveCurveHeight W + log 1729

def IsAbelianHeightsEqPred804 : Prop := IsAbelianHeightsNeZeroPred2 → AbelianHeightsStruct156

def IsAbelianHeightsExistsPred268 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    naiveCurveHeight W ≤ 12 * finrankNormSumDef W + 6 * log (1 + ht (jInv W)) + C

def IsAbelianHeightsEqPred738 : Prop := IsAbelianHeightsNeZeroPred2 → IsNormExistsPred58 → IsAbelianHeightsExistsPred268

def PrimeSpectrumIdealNormIdealStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naiveCurveHeight W ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AbelianHeightsStruct40 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (jInv W / 1728) ≤ (1 + ε) * logarithmicRadical (jInv W / 1728) + B) →
      (1 - 5 * ε) / 6 * naiveCurveHeight W ≤ (1 + ε) * (logTameCond W + 9) + B

def IsAbelianHeightsEqPred778 : Prop :=
  PrimeSpectrumValStruct20 → PrimeSpectrumIdealNormIdealStruct12 → AbelianHeightsStruct186 → PrimeSpectrumIdealNormIdealStruct → AbelianHeightsStruct40

def IsAbelianHeightsEqPred740 : Prop := AbelianHeightsStruct40 → AbelianHeightsStruct156 → IsAbelianHeightsEqPred86 ∧ IsAbelianHeightsEqPred224

def CombinatoricsGraphNs954 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def IsAbelianHeightsEqPred676 : Prop :=
  IsAbelianHeightsNeZeroPred2 → IsAbsNeZeroPred42 → IsNormNeZeroPred2 → CombinatoricsGraphNs954 → IsAbsExistsPred280 →
    IsAbelianHeightsExistsPred222 ∧ IsNormExistsPred98 ∧ IsProdExistsPred16

def IsAbelianHeightsLePred42 : Prop :=
  IsAbelianHeightsNeZeroPred2 → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → IsAbsNeZeroPred52 ε K) → IsAbelianHeightsNeZeroPred80

def IsAbelianHeightsEqPred208 : Prop := IsAbelianHeightsNeZeroPred2 → IsNormExistsPred58 → IsAbelianHeightsExistsPred222 → IsAbsExistsPred280

def IsCoprimeAbsExistsPred8 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      abelianHeightsDef_422 W ≤ 4 * naturalRadical (a * b * c)

def IsAbelianHeightsEqPred112 : Prop := IsCoprimeAbsExistsPred8 → IsAbsExistsPred280 → IsAbelianHeightsExistsPred226

end Corollaries
