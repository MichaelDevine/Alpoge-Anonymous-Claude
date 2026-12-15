module
public import Proofs.MatrixLinear.MatrixLinearNs326AlgebraMvpolyPoly116

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial

abbrev PolynomialRingsNs1082 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def PolynomialRingsNs1082.IsCardLePred2 {q N : ℕ} (μ : PolynomialRingsNs1082 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def IsMatrixCoeffMatrixLePred {K : Type} [CommRing K] {q N : ℕ} (e : PolynomialRingsNs1082 q N → MvPolynomial (Fin q) K) :
    Matrix (PolynomialRingsNs1082 q N) (PolynomialRingsNs1082 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.IsCardLePred2

def mvpolyPolySuppDef_64 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def suppCoeffMvpolyDef {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
