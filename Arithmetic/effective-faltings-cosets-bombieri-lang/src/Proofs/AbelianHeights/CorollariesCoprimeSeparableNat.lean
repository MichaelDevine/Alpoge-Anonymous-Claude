module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsCoprimeSeparableNatDegExistsPred4 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (naturalRadical b.natAbs : ℝ)

def IsCoprimeSeparableNatDegExistsPred2 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def IsCoprimeSeparableNatDegNeZeroPred : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def IsCoprimeSeparableNatDegNeZeroPred4 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ IsPrimeDvdPred22 t.2.1}.Finite

def IsAbelianHeightsEqPred1160 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegExistsPred4

def IsAbelianHeightsEqPred1106 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegExistsPred2

def IsAbelianHeightsEqPred794 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegNeZeroPred

def IsAbelianHeightsEqPred260 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegNeZeroPred4

def ConvexMeasureNs118 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → coeffNatDegSumDef_18 f a b ≠ 0 → d * y ^ m = coeffNatDegSumDef_18 f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def IsSeparableNatDegAbsLePred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def IsCoprimeSeparableNatDegExistsPred6 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ coeffNatDegSumDef_18 f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = coeffNatDegSumDef_18 f q.1 q.2}.Finite

open Classical in
def PolynomialRingsStruct240 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = coeffNatDegSumDef_18 f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def IsAbelianHeightsEqPred222 : Prop := IsCoprimeSeparableNatDegExistsPred → ConvexMeasureNs118

def IsAbelianHeightsEqPred1036 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegAbsLePred

def IsAbelianHeightsEqPred436 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeSeparableNatDegExistsPred6

def IsAbelianHeightsEqPred388 : Prop := IsCoprimeSeparableNatDegExistsPred → PolynomialRingsStruct240

def prodDef_52 (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def IsAbelianHeightsExistsPred286 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (naturalRadical (prodDef_52 k n) : ℝ)

def IsAbelianHeightsExistsPred194 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (abelianHeightsDef_350 (prodDef_52 k n) : ℝ)

def IsAbsLePred78 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ IsPrimeDvdPred22 (prodDef_52 k n : ℤ)}.Finite

def IsAbsLePred46 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ IsPrimeDvdPred22 (n.choose k : ℤ)}.Finite

def IsAbelianHeightsEqPred974 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbelianHeightsExistsPred286

def IsAbelianHeightsEqPred404 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbelianHeightsExistsPred194

def IsAbelianHeightsEqPred878 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbsLePred78

def IsAbelianHeightsEqPred934 : Prop := IsCoprimeSeparableNatDegExistsPred → IsAbsLePred46

def IsCoprimeAbsNePred : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, naturalRadical (q.1.1 + i * q.1.2) = naturalRadical (q.2.1 + i * q.2.2)}.Finite

def IsAbelianHeightsEqPred236 : Prop := IsCoprimeSeparableNatDegExistsPred → IsCoprimeAbsNePred

def IsSeparableNatDegExistsPred6 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (naturalRadical (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def IsSeparableNatDegExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (naturalRadical (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def IsSeparableNatDegAbsNeZeroPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def IsAbelianHeightsEqPred272 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegExistsPred6

def IsAbelianHeightsEqPred182 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegExistsPred

def IsAbelianHeightsEqPred922 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegAbsNeZeroPred

def AbelianHeightsNs198 : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def IsAbelianHeightsEqPred586 : Prop := IsMvpolyPolyAbsExistsPred42 → AbelianHeightsNs198

def IsPrimeSpectrumIdealNormIdealExistsPred38 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsPrimeSpectrumValAbsExistsPred (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def IsAbsPropPred56 (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * IsAbsPropPred56 P Q (n + 1) - Q * IsAbsPropPred56 P Q n

def IsCoprimeAbsNeZeroPred4 : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | IsPrimeDvdPred22 (IsAbsPropPred56 P Q n)}.Finite

def AbelianHeightsStruct190 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsAbelianHeightsExistsPred182 F → IsPrimeSpectrumIdealNormIdealExistsPred38 F

def AbelianHeightsStruct34 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsAbelianHeightsExistsPred182 F → IsPrimeSpectrumValAbsExistsPred F

def IsAbelianHeightsEqPred440 : Prop := Uniform2 → IsCoprimeAbsNeZeroPred4

def IsPrimeCoprimeAbsExistsPred : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (naturalRadical k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def IsAbelianHeightsEqPred1152 : Prop := IsAbsExistsPred270 → IsPrimeCoprimeAbsExistsPred

end Corollaries
