module
public import Proofs.NumberField.NumberFieldPlacePoly9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
open Polynomial NumberField Height Module

abbrev mvpolyDef_22 (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev aux_sym_765 (M n : ℕ) := MvPolynomial (Fin n) (mvpolyDef_22 M)

abbrev auxDef_473 (M n : ℕ) := MvPolynomial (Fin n) (aux_sym_765 M n)

def mvpolySumDef_17 (M : ℕ) : (mvpolyDef_22 M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def polySumDef_5 {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def polyDef_163 (M : ℕ) : mvpolyDef_22 M := resultant (mvpolySumDef_17 M) (derivative (mvpolySumDef_17 M))

def mvpolyDef_330 {M n : ℕ} (i : Fin n) : auxDef_473 M n := MvPolynomial.C (MvPolynomial.X i)

def auxDef_2734 {M n : ℕ} (i : Fin n) : auxDef_473 M n := MvPolynomial.X i

def idealAlgHomEvalDef (M n N : ℕ) : Ideal (auxDef_473 M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    auxDef_2734 i ^ N - ((mvpolySumDef_17 M).map (algebraMap (mvpolyDef_22 M) (auxDef_473 M n))).eval (mvpolyDef_330 i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def mvpolyRingHomAlgHomDef_13 (b : Fin M → F) : mvpolyDef_22 M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def aux_sym_3419 (b : Fin M → F) (t : Fin n → F) : aux_sym_765 M n →+* F := MvPolynomial.eval₂Hom (mvpolyRingHomAlgHomDef_13 b) t

def mvpolyRingHomEvalDef_8 (b : Fin M → F) (t y : Fin n → F) : auxDef_473 M n →+* F := MvPolynomial.eval₂Hom (aux_sym_3419 b t) y

end Eval

def numberFieldFinrankLogDef_60 {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  AuxNs336 N M * ∑ i, aux_decl_633 (polySumDef_5 b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
