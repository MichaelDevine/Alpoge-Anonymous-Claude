module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

def IsAbelianHeightsEqPred4 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (A d n)

def IsAbelianHeightsEqPred670 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)

def abelianHeightsDef_430 : ℕ := 80

def abelianHeightsDef_706 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def core_arithmetic_eq_lem_2766 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + abelianHeightsDef_706 A d * (g + 1)

def IsCoreArithmeticLePred510 (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def abelianHeightsDef_528 (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def abelianHeightsDef_682 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  IsCoreArithmeticLePred510 d (core_arithmetic_eq_lem_2766 A d g)

def abelianHeightsDef_810 (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := abelianHeightsDef_528 d (abelianHeightsDef_682 A d g)

def abelianHeightsDef_708 (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def abelianHeightsDef_628 (K : ℕ → ℕ) : ℕ := abelianHeightsDef_708 (K 82) + 1

def abelianHeightsDef_294 (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ abelianHeightsDef_706 A 1

def PrimeStruct42 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ IsMatrixZmodExistsPred4 W p → IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + C

def PrimeSpectrumDiscrFinrankStruct12 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ IsMatrixZmodExistsPred4 W p →
      ht (jInv W) ≤ 85 * primeSpectrumIdealNormIdealDef_14 W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def primeSpectrumDef_24 (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv W ∧
    (∀ v ∉ S, condExp v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ IsMatrixZmodExistsPred4 W p}

def IsPrimeSpectrumPropPred4 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def IsPolyCoeffNatDegExistsPred4 {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def IsArtinGaloisEqPred1404 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    IsPrimeSpectrumPropPred4 F S g → ∀ j ∈ primeSpectrumDef_24 F S, ht j ≤ H (finrank ℚ F) g

def PrimeSpectrumFinrankStruct2 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    IsPrimeSpectrumPropPred4 F S g → ∀ j ∈ primeSpectrumDef_24 F S,
      IsPolyCoeffNatDegExistsPred4 (finrank ℚ F) (c (finrank ℚ F) g) j

def PrimeSpectrumFinrankNcardStruct (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    IsPrimeSpectrumPropPred4 F S g → (primeSpectrumDef_24 F S).encard ≤ m (finrank ℚ F) g

def IsPrimeCoprimeNeZeroPred4 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ abelianHeightsDef_422 W →
    p.Prime → 13 ≤ p → IsMatrixZmodExistsPred4 (W.baseChange ℚ) p

def IsPrimeCoprimeNeZeroPred (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ IsMatrixZmodExistsPred4 (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def IsAbelianHeightsEqPred246 : Prop := PrimeStruct42 abelianHeightsDef_430

def IsAbelianHeightsEqPred780 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, IsAbelianHeightsEqPred4 A → PrimeSpectrumDiscrFinrankStruct12 (abelianHeightsDef_706 A) ∧
    IsArtinGaloisEqPred1404 (core_arithmetic_eq_lem_2766 A) ∧
    PrimeSpectrumFinrankStruct2 (abelianHeightsDef_682 A) ∧ PrimeSpectrumFinrankNcardStruct (abelianHeightsDef_810 A)

def IsAbelianHeightsEqPred1100 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, IsAbelianHeightsEqPred4 A →
    IsPrimeCoprimeNeZeroPred (abelianHeightsDef_294 A) ∧ IsPrimeCoprimeNeZeroPred4 (abelianHeightsDef_294 A + 1)

def IsAbelianHeightsEqPred1158 : Prop :=
  ∀ K : ℕ → ℕ, IsAbelianHeightsEqPred670 K → IsPrimeCoprimeNeZeroPred4 (abelianHeightsDef_628 K)

def CoreArithmeticNs3688 : Prop :=
  Computable abelianHeightsDef_708 ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (abelianHeightsDef_706 A) ∧
    Computable₂ (core_arithmetic_eq_lem_2766 A) ∧ Computable₂ (abelianHeightsDef_682 A) ∧
    Computable₂ (abelianHeightsDef_810 A)

end Corollaries.AbelianHeightsNs352
