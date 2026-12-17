import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

variable {R : Type*} [CommRing R]

def aux_sym_7834 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def polyFinsetCoeffDef_16 (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def auxDef_1480 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (aux_sym_7834 G).natDegree + ∑ j ∈ Finset.range (aux_sym_7834 G).natDegree,
    C (polyFinsetCoeffDef_16 δ e ((aux_sym_7834 G).coeff j) * polyFinsetCoeffDef_16 δ e
        (aux_sym_7834 G).leadingCoeff ^ ((aux_sym_7834 G).natDegree - 1 - j)) *
      X ^ j

end aux_sym_4781.AuxNs4211
