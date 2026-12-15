import Proofs.CoreArithmetic.Arithmetic2Mono

namespace Arithmetic2.E.CoreArithmeticNs190
open NumberField IsDedekindDomain

def IsLogCoprimeLtPred : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcStatement.ht ((a : ℚ) / c) = Real.log c

def IsPrimeSpectrumIdealNormIdealIffPred : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)

def IsPrimeSpectrumIdealNormIdealEqPred : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal

def IsLogCoprimeLePred : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcStatement.logarithmicRadical ((a : ℚ) / c) ≤ Real.log (AbcStatement.naturalRadical (a * b * c))

def IsAbelianHeightsEqPred908 : Prop := IsPrimeSpectrumIdealNormIdealIffPred → IsPrimeSpectrumIdealNormIdealEqPred → IsLogCoprimeLePred

def IsAbelianHeightsLePred52 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcStatement.ArtinGaloisNs1958 d ε A → AbcStatement.ArtinGaloisNs1958 d ε A'

def IsAbelianHeightsLePred56 : Prop :=
  IsLogCoprimeLtPred → IsLogCoprimeLePred → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcStatement.ArtinGaloisNs1958 1 ε A → AbcStatement.NaturalInequalityAt ε ((3 ^ A : ℕ) : ℝ)

end Arithmetic2.E.CoreArithmeticNs190
