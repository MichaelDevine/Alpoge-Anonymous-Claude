import Proofs.PolynomialRings.EConstantH
import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs2296
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def IsAbsMvpolyPolyLePred (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def IsAbsLePred94 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end ExplicitBounds.PolynomialRingsNs2296
