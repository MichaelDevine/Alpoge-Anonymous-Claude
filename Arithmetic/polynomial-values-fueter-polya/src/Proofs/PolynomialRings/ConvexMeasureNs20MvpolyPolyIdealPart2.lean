module
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
open MvPolynomial

def IsMvpolyPolyIdealLePred : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (H : MvPolynomial (Fin m) ℚ), I.IsPrime →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I) ≤ 2 → H ∉ I →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ (I ⊔ Ideal.span {H})) ≤ 1

def PolynomialRingsNs2086 : Prop := ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℚ), Irreducible F →
  (Ideal.span {F}).IsPrime ∧ ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) = (m - 1 : ℕ)

def mvpolyPolyIdealDef_22 {m k : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Ideal (MvPolynomial (Fin (m + k)) ℚ) :=
  Ideal.map (rename (Fin.castAdd k)) I ⊔
    Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))

def PolynomialRingsNs670 : Prop := ∀ (m k : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ),
  ((mvpolyPolyIdealDef_22 I P).IsPrime ↔ I.IsPrime) ∧
    ringKrullDim (MvPolynomial (Fin (m + k)) ℚ ⧸ mvpolyPolyIdealDef_22 I P) = ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I)

end Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
