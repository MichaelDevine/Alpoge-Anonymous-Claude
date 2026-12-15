import Proofs.PolynomialRings.CurveHeightsMvpolyPolyNat

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

def artin_galois_eq_lem_7100 (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (ArtinGaloisNs1316 F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def IsSumEqZeroPred6 (G : MvPolynomial (Fin 3) F) (u v : F) : (ArtinGaloisNs1316 F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * artin_galois_eq_lem_7100 u v G

def value_2 {L : Type} [Field L] (H : (ArtinGaloisNs1316 L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (ArtinGaloisNs1316 F)[X]) : (ArtinGaloisNs1316 L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
