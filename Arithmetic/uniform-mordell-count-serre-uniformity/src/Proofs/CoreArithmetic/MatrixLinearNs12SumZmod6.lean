module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Real UpperHalfPlane Corollaries
open scoped Classical

noncomputable def sumZmodDef_6 (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def CoreArithmeticNs2706 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ≤ sumZmodDef_6 c (2 * π * τ.im / (48 * p))

def CoreArithmeticNs1310 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    sumZmodDef_6 c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2

def IsZmodLePred16 : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    sumZmodDef_6 c β ^ 2 ≤ 4 * (1 + 1 / √β) * sumZmodDef_6 c (2 * β)

def IsPrimeNormSumLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2

def CoreArithmeticNs784 : Prop := CoreArithmeticNs2706 → CoreArithmeticNs1310 → IsZmodLePred16 → IsPrimeNormSumLePred

def CoreArithmeticNs858 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    sumPrimeZmodDef (primeSumZmodDef_4 c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def IsNormSumLePred16 : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def IsPrimeNormAbsExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖sumPrimeZmodDef (primeSumZmodDef_4 c τ) a b‖ ≤ (∑ x : ZMod p, ‖primeSumZmodDef_4 c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def CoreArithmeticNs992 : Prop := CoreArithmeticNs858 → IsNormSumLePred16 → CoreArithmeticNs1310 → IsPrimeNormAbsExistsPred2

def IsCoreArithmeticEqPred1692 : Prop := IsPrimeNormSumLePred → IsPrimeNormAbsExistsPred2 → Corollaries.IsPrimeNormAbsExistsPred

end Arithmetic2.Variants.MatrixLinearNs12
