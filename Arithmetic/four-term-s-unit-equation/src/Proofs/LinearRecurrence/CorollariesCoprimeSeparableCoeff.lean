module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Real Polynomial AbcStatement

def IsCoprimeSeparableCoeffNeZeroPred10 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsCoprimeSeparableCoeffNeZeroPred2 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical (coeffNatDegSumDef_18 f a b).natAbs : ℝ)

def IsSeparableCoeffNatDegNeZeroPred2 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical (f.eval m).natAbs : ℝ)

def IsSeparableCoeffNatDegLePred10 (D C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      IsAbelianHeightsNeZeroPred62 F (1 / ((D f.natDegree H n : ℝ) + 1)) B →
        IsNatDegNeZeroPred4 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (B + C f.natDegree H n)

def IsSeparableCoeffNatDegLePred6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    CoreArithmeticNs12 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => (A f.natDegree H d n : ℝ) * (1 + L))

def IsSeparableCoeffNatDegLePred8 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    CoreArithmeticNs12 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1)) (fun L => L / d + (C f.natDegree H d n : ℝ))

def IsAbelianHeightsEqPred4 (F : Type) [Field F] [NumberField F] (K : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * logarithmicRadical x + K n

def IsSeparableCoeffNatDegLePred2 (F : Type) [Field F] [NumberField F] (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    IsNatDegNeZeroPred4 F (f.map (Int.castRingHom ℚ)) (1 / ((n : ℝ) + 1)) (C f.natDegree H n)

end Corollaries
