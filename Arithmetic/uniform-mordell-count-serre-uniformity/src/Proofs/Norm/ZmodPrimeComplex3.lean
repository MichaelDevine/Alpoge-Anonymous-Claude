module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real UpperHalfPlane AuxNs3019
open scoped Classical

noncomputable def zmodExpSumDef (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def AuxNs4641 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ≤ zmodExpSumDef c (2 * π * τ.im / (48 * p))

def AuxNs2312 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    zmodExpSumDef c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2

def zmodDef_239 : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    zmodExpSumDef c β ^ 2 ≤ 4 * (1 + 1 / √β) * zmodExpSumDef c (2 * β)

def zmodPrimeNormDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2

def AuxNs1470 : Prop := AuxNs4641 → AuxNs2312 → zmodDef_239 → zmodPrimeNormDef_4

def AuxNs1595 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    zmodPrimeComplexDef_3 (zmodComplexExpDef c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def complexNormExpDef_15 : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def zmodPrimeNormDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖zmodPrimeComplexDef_3 (zmodComplexExpDef c τ) a b‖ ≤ (∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def AuxNs1810 : Prop := AuxNs1595 → complexNormExpDef_15 → AuxNs2312 → zmodPrimeNormDef_5

def auxDef_7894 : Prop := zmodPrimeNormDef_4 → zmodPrimeNormDef_5 → AuxNs3019.zmodPrimeNormDef_2

end aux_sym_5167.AuxNs105.aux_sym_66
