module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsAbelianHeightsEqPred192 : Prop := Uniform2 → IsSeparableExistsPred4

def IsAbelianHeightsEqPred476 : Prop := IsCoreArithmeticExistsPred98 → IsSeparableExistsPred14

def AbelianHeightsStruct158 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsAbelianHeightsExistsPred182 F → IsSeparableExistsPred6 F

def IsAbelianHeightsEqPred820 : Prop := IsSeparableExistsPred4 → IsCoprimeSeparableNatDegExistsPred

def IsAbelianHeightsNeZeroPred62 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (logarithmicRadical y + B)

def IsAbelianHeightsExistsPred238 (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), IsAbelianHeightsNeZeroPred62 F δ B → IsNatDegNeZeroPred4 F f ε (B + C)

def IsSeparableEqPred6 : Prop := ∀ f : ℚ[X], f.Separable → IsAbelianHeightsExistsPred238 f

def abelianHeightsDef_184 {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsNcardAbsEqZeroPred2 (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def AbelianHeightsStruct188 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → IsAbelianHeightsNeZeroPred62 F δ B → -log 2 ≤ B

def AbelianHeightsStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → abelianHeightsDef_184 y ≤ ht y

def IsCoprimeNatDegAbsExistsPred : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def PrimeSpectrumIdealNormIdealStruct28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def IsAbelianHeightsExistsPred172 : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → IsNatDegNeZeroPred4 F f ε B → IsNatDegNeZeroPred4 F g ε (B + C)

def IsPolyCardNatDegExistsPred : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def IsPolyProdNeZeroPred : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → IsAbelianHeightsExistsPred238 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def IsDerivSeparableNatDegExistsPred2 : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def IsDerivNatDegExistsPred : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    IsAbelianHeightsExistsPred238 g → IsAbelianHeightsExistsPred238 G

def IsPolySeparableProdExistsPred : Prop :=
  ∀ f : ℚ[X], f.Separable → IsNcardAbsEqZeroPred2 f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def IsDerivSeparableNatDegExistsPred : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < IsNcardAbsEqZeroPred2 f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    IsNcardAbsEqZeroPred2 g < IsNcardAbsEqZeroPred2 f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def IsAbelianHeightsEqPred690 : Prop :=
  AbelianHeightsStruct10 → IsCoprimeNatDegAbsExistsPred → PrimeSpectrumIdealNormIdealStruct28 → AbelianHeightsStruct188 → IsPolyCardNatDegExistsPred → IsPolyProdNeZeroPred

def IsAbelianHeightsEqPred924 : Prop := AbelianHeightsStruct10 → IsCoprimeNatDegAbsExistsPred → PrimeSpectrumIdealNormIdealStruct28 → IsAbelianHeightsExistsPred172

def IsAbelianHeightsEqPred1140 : Prop :=
  AbelianHeightsStruct10 → IsCoprimeNatDegAbsExistsPred → PrimeSpectrumIdealNormIdealStruct28 → AbelianHeightsStruct188 → IsDerivNatDegExistsPred

def IsAbelianHeightsEqPred824 : Prop := IsDerivSeparableNatDegExistsPred2 → IsDerivSeparableNatDegExistsPred

def IsAbelianHeightsEqPred412 : Prop :=
  AbelianHeightsStruct188 → IsAbelianHeightsExistsPred172 → IsPolyProdNeZeroPred → IsDerivNatDegExistsPred → IsPolySeparableProdExistsPred → IsDerivSeparableNatDegExistsPred → IsSeparableEqPred6

def IsAbelianHeightsEqPred1168 : Prop := IsSeparableEqPred6 → IsAbelianHeightsEqPred192

def IsAbelianHeightsEqPred14 : Prop := IsSeparableEqPred6 → IsAbelianHeightsEqPred476

def IsAbelianHeightsEqPred902 : Prop := IsSeparableEqPred6 → AbelianHeightsStruct158

def IsPrimeDvdPred22 (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def abelianHeightsDef_350 (m : ℕ) : ℕ := m.primeFactors.sup id

def ncardAbsDef_2 (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def IsCoprimeSeparableNatDegExistsPred8 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    coeffNatDegSumDef_18 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (naturalRadical (coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsSeparableNatDegAbsExistsPred8 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical (f.eval n).natAbs : ℝ)

def IsSeparableNatDegAbsExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (abelianHeightsDef_350 (f.eval n).natAbs : ℝ)

def IsAbsNeZeroPred54 : Prop :=
  ∀ f : ℤ[X], 3 ≤ ncardAbsDef_2 f → {n : ℤ | f.eval n ≠ 0 ∧ IsPrimeDvdPred22 (f.eval n)}.Finite

def IsCoprimeAbsNeZeroPred10 : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ IsPrimeDvdPred22 (q.1 + k * q.2)}.Finite

def IsAbsExistsPred246 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def PrimeSpectrumCoprimeSeparableStruct2 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def IsSumLePred14 (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def IsAbsEqPred10 : Prop := {t : ℕ × ℕ × ℕ × ℕ | IsSumLePred14 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def IsAbelianHeightsEqPred978 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegExistsPred8

def IsAbelianHeightsEqPred960 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegAbsExistsPred8

def IsAbelianHeightsEqPred1156 : Prop := IsSeparableNatDegAbsExistsPred8 → IsSeparableNatDegAbsExistsPred

def IsAbelianHeightsEqPred592 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbsNeZeroPred54

def IsAbelianHeightsEqPred660 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeAbsNeZeroPred10

def IsAbelianHeightsEqPred282 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbsExistsPred246

def AbelianHeightsStruct62 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsSeparableExistsPred6 F → PrimeSpectrumCoprimeSeparableStruct2 F

def IsAbelianHeightsEqPred1190 : Prop := IsAbelianHeightsExistsPred226 → IsAbsNeZeroPred54 → IsAbsEqPred10

end Corollaries
