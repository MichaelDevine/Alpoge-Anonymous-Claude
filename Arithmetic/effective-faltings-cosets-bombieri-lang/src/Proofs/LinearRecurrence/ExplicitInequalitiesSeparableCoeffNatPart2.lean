module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic736
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdExistsPred20
public import Proofs.LinearRecurrence.CoreArithmeticNs1844SeparableNatDeg

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Polynomial Arithmetic2.CoreArithmeticNs1844

def IsSeparableCoeffNatDegNeZeroPred (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (naturalRadical (f.eval m).natAbs : ℝ)

def CoreArithmeticNs1514 : Prop := ∀ T : ℕ → ℕ → ℕ, IsCoreArithmeticLePred368 T → IsSeparableCoeffNatDegNeZeroPred (coreArithmeticDef_736 T)

def CoreArithmeticNs474 : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def LinearRecurrenceNs74 : Prop :=
  CoreArithmeticNs474 → ∀ R : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred R →
    IsProdLePred26 (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def IsProdLePred6 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (IsProdLePred20 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def CoreArithmeticNs2432 : Prop :=
  CoreArithmeticNs3148 → CoreArithmeticNs3102 → ∀ c : ℕ → ℕ → ℕ, IsProdLePred26 c →
    IsProdLePred6 (coreArithmeticDef_2262 c)

def CombinatoricsGraphNs188 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def IsPrimeSeparableCoeffNeZeroPred (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (primeProdDef_10 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def CoreArithmeticNs776 : Prop :=
  CoreArithmeticNs296 → CombinatoricsGraphNs188 → ∀ R : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred R →
    IsPrimeSeparableCoeffNeZeroPred (coreArithmeticDef_2276 R)

def CoreArithmeticNs2098 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_736 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (coreArithmeticDef_2654 T) ∧ Computable₂ (coreArithmeticDef_1742 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_1828 T x.1 x.2.1 x.2.2)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
