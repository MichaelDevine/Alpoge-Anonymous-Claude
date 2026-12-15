module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial

abbrev MvpolyPolyStruct360 (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def mvpolyPolyDef_92 {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def IsIdealPropPred18 {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (MvpolyPolyStruct360 n)) (f : MvpolyPolyStruct360 n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev MvpolyPolyStruct124 {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) [℘.IsPrime] : Type := FractionRing (MvpolyPolyStruct360 n ⧸ ℘)

def mvpolyPolyIdealDef_10 {n : ℕ} (℘ : Ideal (MvpolyPolyStruct360 n)) [℘.IsPrime] : (MvpolyPolyStruct124 ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (MvpolyPolyStruct360 n ⧸ ℘) (MvpolyPolyStruct124 ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end Arithmetic2.CoreArithmeticNs3454
