import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {R : Type*} [CommRing R]

def mvpolyPolyMvpolyDef_302 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def mvpolyPolyCoeffDef_32 (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def coeffNatDegSumDef_2 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (mvpolyPolyMvpolyDef_302 G).natDegree + ∑ j ∈ Finset.range (mvpolyPolyMvpolyDef_302 G).natDegree,
    C (mvpolyPolyCoeffDef_32 δ e ((mvpolyPolyMvpolyDef_302 G).coeff j) * mvpolyPolyCoeffDef_32 δ e
        (mvpolyPolyMvpolyDef_302 G).leadingCoeff ^ ((mvpolyPolyMvpolyDef_302 G).natDegree - 1 - j)) *
      X ^ j

end ExplicitBounds.ArtinGaloisNs1930
