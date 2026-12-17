module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs1820

def mvpolyMatrixIdealDef_9 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  AuxNs1904 τ → (∀ z, aux_sym_3667 M τ z ≠ 0) → DenseRange (aux_sym_5201 τ) →
  (∀ c, Differentiable ℂ fun z => aux_sym_3667 M τ z c) →
  mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap aux_sym_7787 ℂ)) (mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs1820
