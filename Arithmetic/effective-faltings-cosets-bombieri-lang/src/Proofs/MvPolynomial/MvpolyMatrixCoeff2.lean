module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap10

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial

abbrev AuxNs3235 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def AuxNs3235.finsuppDef_2 {q N : ℕ} (μ : AuxNs3235 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def matrixCoeffDef_6 {K : Type} [CommRing K] {q N : ℕ} (e : AuxNs3235 q N → MvPolynomial (Fin q) K) :
    Matrix (AuxNs3235 q N) (AuxNs3235 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.finsuppDef_2

def coeffSumDef_11 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def mvpolyCoeffISupDef {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end aux_sym_5167.AuxNs409.AuxNs952
