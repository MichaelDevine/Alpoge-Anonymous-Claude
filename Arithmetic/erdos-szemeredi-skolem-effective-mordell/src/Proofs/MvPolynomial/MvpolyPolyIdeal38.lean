module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial

abbrev mvpolyDef_291 (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def coeffDef_3 {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def mvpolyIdealAevalDef_12 {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (mvpolyDef_291 n)) (f : mvpolyDef_291 n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev auxDef_4370 {n : ℕ} (℘ : Ideal (mvpolyDef_291 n)) [℘.IsPrime] : Type := FractionRing (mvpolyDef_291 n ⧸ ℘)

def mvpolyIdealAlgHomDef {n : ℕ} (℘ : Ideal (mvpolyDef_291 n)) [℘.IsPrime] : (auxDef_4370 ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (mvpolyDef_291 n ⧸ ℘) (auxDef_4370 ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end aux_sym_5167.aux_sym_9420
