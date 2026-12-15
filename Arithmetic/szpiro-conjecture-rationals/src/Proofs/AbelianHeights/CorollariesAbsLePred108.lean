module
public import Proofs.WittSubspace.CorollariesAbelianHeights798
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace Corollaries

open scoped WithZero

def IsAbsLePred108 {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def IsAbsPropPred54 {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (IsAbsLePred108 A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def AbelianHeightsStruct82 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (IsAbsLePred108 A B).toAffine.Point,
      ¬ IsAbsPropPred54 v P → ¬ IsAbsPropPred54 v Q → ¬ IsAbsPropPred54 v (P - Q)

def AbelianHeightsStruct38 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (IsAbsLePred108 A B).toAffine.Point, ¬ IsAbsPropPred54 v ((n + 2).factorial • P)

def IsAbelianHeightsEqPred662 : Prop := AbelianHeightsStruct82 → AbelianHeightsStruct38

def AbelianHeightsStruct54 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (IsAbsLePred108 A B).toAffine.Point, ¬ IsAbsPropPred54 v ((12 : ℕ) • P)

def IsAbelianHeightsEqPred736 : Prop := AbelianHeightsStruct82 → AbelianHeightsStruct54

def IsAbelianHeightsEqPred840 : Prop :=
  AbelianHeightsStruct82 → AbelianHeightsStruct38 → AbelianHeightsStruct54 →
    IsPrimeNeZeroPred18 ∧ IsPadicValPrimeNeZeroPred2 ∧ IsPrimeNeZeroPred

end Corollaries
