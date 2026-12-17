module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace AuxNs3019

open scoped WithZero

def weierstrassDef_42 {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def valuationDef_20 {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (weierstrassDef_42 A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def valuationDef_8 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (weierstrassDef_42 A B).toAffine.Point,
      ¬ valuationDef_20 v P → ¬ valuationDef_20 v Q → ¬ valuationDef_20 v (P - Q)

def valuationExpDef : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (weierstrassDef_42 A B).toAffine.Point, ¬ valuationDef_20 v ((n + 2).factorial • P)

def auxDef_7770 : Prop := valuationDef_8 → valuationExpDef

def valuationExpDef_2 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (weierstrassDef_42 A B).toAffine.Point, ¬ valuationDef_20 v ((12 : ℕ) • P)

def auxDef_8775 : Prop := valuationDef_8 → valuationExpDef_2

def auxDef_10252 : Prop :=
  valuationDef_8 → valuationExpDef → valuationExpDef_2 →
    primeDef_98 ∧ primeDef_88 ∧ primeDef_7

end AuxNs3019
