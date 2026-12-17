module

public import Proofs.Complex.ComplexFinsetIUnion
public import Proofs.Complex.ComplexMod11
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace aux_sym_3002

def aux_sym_9751 (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ aux_sym_6642 m, (X - C (aux_sym_7873 (aux_sym_5569 x τ)))

end aux_sym_3002
