import Proofs.NumberField.NumberFieldMvpolyPoly106

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

def aux_sym_7565 (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (AuxStruct153 F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def aux_sym_864 (G : MvPolynomial (Fin 3) F) (u v : F) : (AuxStruct153 F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * aux_sym_7565 u v G

def aux_sym_42 {L : Type} [Field L] (H : (AuxStruct153 L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (AuxStruct153 F)[X]) : (AuxStruct153 L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end aux_sym_4781.AuxNs1710.aux_sym_7744
