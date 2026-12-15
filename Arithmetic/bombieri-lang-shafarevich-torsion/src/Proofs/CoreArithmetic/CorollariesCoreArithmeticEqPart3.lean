module
public import Proofs.AbelianHeights.CorollariesSzpiroIndex
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def IsCoreArithmeticEqPred2698 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbsNePred14 (abelianHeightsDef_24 K)

def IsCoreArithmeticEqPred2380 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbsNePred22 (abelianHeightsDef_698 K)

def IsCoreArithmeticEqPred632 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbsNeZeroPred68 (abelianHeightsDef_658 K)

def IsCoreArithmeticEqPred318 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbsNeZeroPred8 (abelianHeightsDef_658 K)

def IsCoreArithmeticEqPred2710 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    IsAbelianHeightsNeZeroPred46 (abelianHeightsDef_478 K)

def IsCoreArithmeticEqPred230 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsAbelianHeightsNeZeroPred86 (abelianHeightsDef_330 K)

def IsCoreArithmeticEqPred1724 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsNormNeZeroPred20 (abelianHeightsDef_248 K)

def IsCoreArithmeticEqPred2610 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    IsProdNeZeroPred2 (abelianHeightsDef_774 K)

def IsComputableEqPred126 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (abelianHeightsDef_24 K) ∧ Computable (abelianHeightsDef_698 K) ∧ Computable (abelianHeightsDef_658 K) ∧
      Computable (abelianHeightsDef_478 K) ∧ Computable (abelianHeightsDef_330 K) ∧
      Computable (abelianHeightsDef_248 K) ∧ Computable (abelianHeightsDef_774 K)

def IsCoreArithmeticEqPred1410 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, ArtinGaloisNs1958 d (1 / ((t : ℝ) + 1)) (A d t)) →
    IsDiscrFinrankAbsNeZeroPred10 (abelianHeightsDef_796 A) ∧ IsDiscrFinrankAbsNeZeroPred4 (abelianHeightsDef_796 A)

def IsCoreArithmeticEqPred2044 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt d (1 / ((t : ℝ) + 1)) (C d t)) →
    SzpiroFieldSharpWith (szpiroFieldSharpConst C) ∧ JInvariantHeightFieldSharpWith (szpiroFieldSharpConst C)

def IsCoreArithmeticEqPred1180 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, ArtinGaloisNs1958 d (1 / ((t : ℝ) + 1)) (A d t)) →
    IsDiscrFinrankAbsNeZeroPred (abelianHeightsDef_796 A) ∧ IsDiscrFinrankAbsNeZeroPred8 (abelianHeightsDef_392 A)

def IsCoreArithmeticEqPred634 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt d (1 / ((t : ℝ) + 1)) (C d t)) →
    GeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst C) ∧
      IsDiscrFinrankAbsNeZeroPred2 (abelianHeightsDef_710 C)

def IsCoreArithmeticEqPred2658 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, ArtinGaloisNs1958 d (1 / ((t : ℝ) + 1)) (A d t)) →
    IsPrimeSpectrumIdealNormIdealNeZeroPred2 (abelianHeightsDef_520 A)

def IsComputableEqPred42 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (abelianHeightsDef_796 A) ∧ Computable₂ (szpiroFieldSharpConst A) ∧
      Computable₂ (abelianHeightsDef_392 A) ∧ Computable₂ (abelianHeightsDef_710 A) ∧
      Computable (abelianHeightsDef_520 A)

def IsCoreArithmeticEqPred2482 : Prop := IsAbelianHeightsEqPred164 → IsAbelianHeightsLePred100 → IsCoreArithmeticEqPred2698

def IsCoreArithmeticEqPred354 : Prop := IsAbelianHeightsEqPred164 → IsAbelianHeightsLePred30 → IsCoreArithmeticEqPred2380

def IsCoreArithmeticEqPred2140 : Prop :=
  IsAbelianHeightsEqPred164 → IsAbelianHeightsLePred30 → IsAbelianHeightsNeZeroPred84 → IsAbelianHeightsLePred20 → IsCoreArithmeticEqPred632

def IsCoreArithmeticEqPred1684 : Prop := IsCoreArithmeticEqPred632 → IsCoreArithmeticEqPred318 ∧ IsCoreArithmeticEqPred2710

def IsCoreArithmeticEqPred2818 : Prop := IsAbelianHeightsNeZeroPred80 → IsCoreArithmeticEqPred230

def IsCoreArithmeticLePred116 : Prop :=
  IsAbsNeZeroPred42 → IsNormNeZeroPred2 →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → IsAbsNeZeroPred52 ε K) → IsCoreArithmeticEqPred1724

def IsCardLePred130 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def IsCoreArithmeticEqPred2184 : Prop :=
  IsCardLePred130 → IsCoreArithmeticEqPred632 → IsCoreArithmeticEqPred2610

def IsCoreArithmeticEqPred346 : Prop :=
  IsAbelianHeightsLtPred18 → PrimeSpectrumValStruct20 → PrimeSpectrumIdealNormIdealStruct12 → AbelianHeightsStruct186 → IsCoreArithmeticEqPred1410

def IsCoreArithmeticEqPred170 : Prop :=
  IsAbelianHeightsLtPred38 → PrimeSpectrumValStruct20 → PrimeSpectrumIdealNormIdealStruct12 → AbelianHeightsStruct186 → IsCoreArithmeticEqPred2044

def IsCoreArithmeticEqPred2716 : Prop := AbelianHeightsStruct40 → AbelianHeightsStruct156 → IsCoreArithmeticEqPred1180

def IsCoreArithmeticEqPred1798 : Prop :=
  AbelianHeightsStruct40 → AbelianHeightsStruct156 → IsCoreArithmeticEqPred634

def IsCoreArithmeticEqPred2814 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, IsDiscrFinrankAbsNeZeroPred4 (abelianHeightsDef_796 A) → IsPrimeSpectrumIdealNormIdealNeZeroPred2 (abelianHeightsDef_520 A)

def IsCoreArithmeticEqPred2364 : Prop :=
  (∀ C : ℕ → ℕ, IsAbsNeZeroPred68 C → IsAbsExistsPred280) ∧ (∀ C : ℕ → ℕ, IsAbsNeZeroPred8 C → IsAbsExistsPred66) ∧
    (∀ C : ℕ → ℕ, IsAbelianHeightsNeZeroPred86 C → IsAbelianHeightsExistsPred222) ∧
    (∀ A : ℕ → ℕ → ℕ, IsDiscrFinrankAbsNeZeroPred10 A → IsDiscrFinrankAbsExistsPred30) ∧
    (∀ A : ℕ → ℕ → ℕ, IsDiscrFinrankAbsNeZeroPred8 A → IsDiscrFinrankAbsExistsPred14)

end Corollaries
