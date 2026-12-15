module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

inductive AbelianHeightsNs354 where
  | val_fld_2236 (n : ℕ)
  | val_fld_5436
  | val_fld_5670
  | val_fld_2224
  | val_fld_2836 (n : ℕ)
  | val_fld_1134
  | val_fld_1782
  | val_fld_6626

def AbelianHeightsNs354.IsPrimeAbsPropPred4 : AbelianHeightsNs354 → ℕ
  | val_fld_2236 n => max n 1
  | val_fld_5436 => 1
  | val_fld_5670 => 2
  | val_fld_2224 => 3
  | val_fld_2836 n => n + 5
  | val_fld_1134 => 7
  | val_fld_1782 => 8
  | val_fld_6626 => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsAbsEqZeroPred26 (W : WeierstrassCurve ℤ_[p]) : AbelianHeightsNs354 → Prop
  | .val_fld_2236 n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .val_fld_5436 => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .val_fld_5670 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .val_fld_2224 => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .val_fld_2836 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .val_fld_2836 (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .val_fld_1134 => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .val_fld_1782 => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .val_fld_6626 => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsModelOf W E ∧ IsAbsEqZeroPred26 W κ ∧
    f + κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1}

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

noncomputable def conductor_2 (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

def AbelianHeightsStruct146 : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def abelianHeightsDef_618 (E : WeierstrassCurve ℚ) : AbelianHeightsStruct146 := Quotient.mk _ E

def IsAbsExistsPred378 (X : ℝ) : Set AbelianHeightsStruct146 :=
  {κ | ∃ E : WeierstrassCurve ℚ, abelianHeightsDef_618 E = κ ∧ E.Δ ≠ 0 ∧ (conductor_2 E : ℝ) ≤ X}

def abelianHeightsDef_798 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def primeDef_272 (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    conductorExponent ((abelianHeightsDef_798 A B).baseChange ℚ_[p])
  else 0

end Corollaries.ConductorCount
