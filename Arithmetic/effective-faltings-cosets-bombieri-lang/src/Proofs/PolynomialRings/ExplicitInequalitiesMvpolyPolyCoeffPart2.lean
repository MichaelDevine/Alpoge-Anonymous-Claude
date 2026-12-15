module
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolySupp

@[expose] public section

open Polynomial

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

def IsMvpolyPolyCoeffExistsPred44 : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → mvpolyPolySuppDef_52 g ≤ IsMatrixLinearLePred68 f.natDegree (mvpolyPolySuppDef_52 f)

def IsPolynomialRingsNeZeroPred56 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def IsNatDegLePred12 : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → mvpolyPolySuppDef_52 f ≤ h → mvpolyPolySuppDef_52 g ≤ h →
    (f.resultant g m n).natAbs ≤ mvpolyPolyDef_106 m n h

def IsMvpolyPolyDegEqZeroPred : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    mvpolyPolySuppDef_52 (IsMatrixMatrixLePred2 n D f) = suppCoeffAbsDef f ∧ (IsMatrixMatrixLePred2 n D f).natDegree ≤ (D + 1) ^ n ∧ (IsMatrixMatrixLePred2 n D f = 0 → f = 0)

def IsMvpolyPolyDegNeZeroPred : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    suppCoeffAbsDef g ≤ IsMatrixLinearLePred68 ((D + 1) ^ n) (suppCoeffAbsDef f)

def CoreArithmeticNs3688 : Prop :=
  Computable₂ absDef_42 ∧ Computable₂ IsMatrixLinearLePred68 ∧ Computable fun a : ℕ × ℕ × ℕ => mvpolyPolyDef_106 a.1 a.2.1 a.2.2

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
