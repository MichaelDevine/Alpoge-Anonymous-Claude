module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial

def IsFinPlaceLogHeightDiscrNeZeroPred (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, ArtinGaloisNs1958 d (1 / ((n : ℝ) + 1)) (A d n)

def IsLogAbsNeZeroPred6 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def IsMvpolyPolyCoprimeNeZeroPred (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → coeffSumDef_4 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def IsLogPrimeCoprimeNeZeroPred4 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      coeffSumDef_4 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def IsNcardCoeffNatDegLePred (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def IsCoreArithmeticEqPred2990 (C : ℕ → ℕ) : Prop := ∀ d, PrimeSpectrumDiscrFinrankStruct16 d (C d)

def IsCoreArithmeticEqPred1566 (C : ℕ → ℕ) : Prop := ∀ d, PrimeSpectrumDiscrFinrankStruct8 d (C d)

def IsCoreArithmeticEqPred1710 (C : ℕ → ℕ) : Prop := ∀ d, PrimeSpectrumDiscrFinrankStruct10 d (C d)

def IsCoreArithmeticEqPred1934 (C : ℕ → ℕ) : Prop := ∀ d, PrimeSpectrumDiscrFinrankStruct14 d (C d)

def IsCoreArithmeticLePred228 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → PrimeSpectrumDiscrFinrankStruct18 d k {2} (C d k)

def IsAbsLePred122 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → PrimeSpectrumDiscrFinrankStruct18 d k {m | 3 ≤ m} (C d k)

def IsCoreArithmeticLePred348 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → PrimeSpectrumDiscrFinrankStruct6 d n ε (C d n N)

def IsCoreArithmeticEqPred1084 (C : ℕ → ℕ) : Prop := ∀ d, PrimeSpectrumFinrankStruct d (C d)

def IsCoreArithmeticEqPred524 (c : ℕ) : Prop := IsLogAbsNeZeroPred6 c

def IsCoprimeNcardCoeffLePred (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → IsMvpolyPolyCoprimeNeZeroPred n (C n)

def IsCoreArithmeticLePred210 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → IsLogPrimeCoprimeNeZeroPred4 n (C n)

def IsCoreArithmeticEqPred246 (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, IsNcardCoeffNatDegLePred k H (C k H)

end CoreArithmeticNs242
