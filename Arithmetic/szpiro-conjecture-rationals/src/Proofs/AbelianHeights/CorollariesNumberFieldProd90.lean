module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def prodDef_90 (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def abelianHeightsDef_422 (W : WeierstrassCurve ℤ) : ℕ := prodDef_90 W.c₄ W.Δ

def IsPrimeDvdPred4 (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def IsAbsExistsPred52 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def IsAbelianHeightsEqPred422 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred52

def IsAbsExistsPred270 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsPrimeDvdPred4 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (prodDef_90 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def IsAbelianHeightsEqPred1008 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred270

def IsAbsExistsPred66 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ)

def IsAbelianHeightsEqPred522 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred66

def IsAbsExistsPred280 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (abelianHeightsDef_422 W : ℝ) ^ (6 + δ)

def IsAbelianHeightsEqPred788 : Prop := IsAbelianHeightsExistsPred226 → IsAbsExistsPred280

def IsPrimeSpectrumAbsExistsPred4 : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧
    abelianHeightsDef_422 W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def valPrimeSpectrumDef_6 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def IsDiscrFinrankAbsExistsPred30 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred122 : Prop := Uniform2 → IsDiscrFinrankAbsExistsPred30

def IsDiscrFinrankAbsExistsPred38 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def IsAbelianHeightsEqPred138 : Prop := IsCoreArithmeticExistsPred98 → IsDiscrFinrankAbsExistsPred38

def IsDiscrFinrankAbsExistsPred18 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤ (6 + δ) * logTameCond W + A * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsEqPred340 : Prop := Uniform2 → IsDiscrFinrankAbsExistsPred18

def IsDiscrFinrankAbsExistsPred34 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv W) ≤ (6 + δ) * (logTameCond W + log |(discr F : ℝ)| / d) + C

def IsAbelianHeightsEqPred400 : Prop := IsCoreArithmeticExistsPred98 → IsDiscrFinrankAbsExistsPred34

def PrimeSpectrumAbsStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = jInv W ∧ ∀ v ∉ S, minDiscOrd v W = 0}.Finite

def IsAbelianHeightsEqPred646 : Prop := IsDiscrFinrankAbsExistsPred18 → PrimeSpectrumAbsStruct4

def IsAbsNeZeroPred22 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (naturalRadical ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def IsAbelianHeightsEqPred164 : Prop := ∀ ε K : ℝ, NaturalInequalityAt ε K → IsAbsNeZeroPred22 ε K

def IsAbsNePred24 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def IsAbelianHeightsLePred100 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → IsAbsNeZeroPred22 ε K → IsAbsNePred24 ε K

def IsAbelianHeightsExistsPred144 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, IsAbsNePred24 ε K) → IsAbsExistsPred52

def IsAbsNePred4 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsPrimeDvdPred4 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (prodDef_90 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def IsAbelianHeightsLePred30 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → IsAbsNeZeroPred22 ε K → IsAbsNePred4 ε K

def IsAbelianHeightsExistsPred196 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, IsAbsNePred4 ε K) → IsAbsExistsPred270

def IsAbelianHeightsNeZeroPred84 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def IsAbsNeZeroPred52 (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (abelianHeightsDef_422 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def IsAbelianHeightsLePred20 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → IsAbelianHeightsNeZeroPred84 → IsAbsNePred4 ε K → IsAbsNeZeroPred52 ε K

def IsAbelianHeightsExistsPred186 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, IsAbsNeZeroPred52 ε K) → IsAbsExistsPred280

def IsAbelianHeightsEqPred432 : Prop := IsAbsExistsPred280 → IsAbsExistsPred66

def IsPrimeSpectrumEqPred2 : Prop := IsAbsExistsPred280 → IsPrimeSpectrumAbsExistsPred4

section h_step_hyp_37374

variable {F : Type} [Field F] [NumberField F]

noncomputable def primeSpectrumPrimeSpectrumDef_12 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (valPrimeSpectrumDef_6 v W.Δ - minDiscOrd v W) / 12

noncomputable def primeSpectrumPrimeSpectrumDef_2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  valPrimeSpectrumDef_6 v W.c₄ - 4 * primeSpectrumPrimeSpectrumDef_12 v W

noncomputable def primeSpectrumPrimeSpectrumDef_16 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  valPrimeSpectrumDef_6 v W.c₆ - 6 * primeSpectrumPrimeSpectrumDef_12 v W

noncomputable def primeSpectrumDef_28 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * primeSpectrumPrimeSpectrumDef_2 v W) (min (2 * primeSpectrumPrimeSpectrumDef_16 v W) (minDiscOrd v W + valPrimeSpectrumDef_6 v (1728 : F)))

end h_step_hyp_37374

def PrimeSpectrumStruct22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → IsModelAt v W W' → ¬ DivAt v W'.Δ (minDiscOrd v W + 1) → ∀ t : ℕ,
      DivAt v W'.c₄ (4 * t) → DivAt v W'.c₆ (6 * t) → DivAt v (6 : F) t

open scoped Classical in
def PrimeSpectrumValStruct20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      primeSpectrumDef_28 v W + (if v.valuation F (jInv W / 1728) ≠ 1 ∨
          v.valuation F (jInv W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        primeSpectrumPrimeSpectrumDef_2 v W + primeSpectrumPrimeSpectrumDef_16 v W + condExp v W + 4 * valPrimeSpectrumDef_6 v (6 : F)

def IsAbelianHeightsEqPred346 : Prop := PrimeSpectrumStruct22 → PrimeSpectrumValStruct20

def PrimeSpectrumIdealNormIdealStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    logMinDisc W ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumPrimeSpectrumDef_16 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (primeSpectrumDef_28 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def AbelianHeightsStruct186 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    logMinDisc W ≤ 5 * logTameCond W + 12 * log 6

def DiscrFinrankAbsStruct10 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc W) (ht (jInv W) - log 1728) ≤
      (1 + ε) * (logTameCond W + 8) + A * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsLtPred18 : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → ArtinGaloisNs1958 d ε A → PrimeSpectrumValStruct20 → PrimeSpectrumIdealNormIdealStruct12 → AbelianHeightsStruct186 →
    DiscrFinrankAbsStruct10 d ε A

def DiscrFinrankAbsStruct (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc W) (ht (jInv W) - log 1728) ≤
      (1 + ε) * (logTameCond W + 8 + log |(discr F : ℝ)| / d) + C

def IsAbelianHeightsLtPred38 : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → SharpInequalityAt d ε C → PrimeSpectrumValStruct20 → PrimeSpectrumIdealNormIdealStruct12 →
    AbelianHeightsStruct186 → DiscrFinrankAbsStruct d ε C

def IsAbelianHeightsExistsPred216 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, DiscrFinrankAbsStruct10 d ε A) → IsDiscrFinrankAbsExistsPred30 ∧ IsDiscrFinrankAbsExistsPred18

def IsAbelianHeightsExistsPred22 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, DiscrFinrankAbsStruct d ε C) →
    IsDiscrFinrankAbsExistsPred38 ∧ IsDiscrFinrankAbsExistsPred34

end Corollaries
