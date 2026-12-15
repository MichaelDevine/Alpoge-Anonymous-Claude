import Proofs.PolynomialRings.DPolynomialRingsLe

namespace Arithmetic2.D

def IsComputableEqPred84 : Prop :=
  ∀ (B blockSize : ℕ → ℕ) (cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ), Computable B → Computable blockSize →
    Computable (fun q : ℕ × ℕ × ℕ => cont_deriv_norm_eq_lem_4 q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => ComplexAnalyticNs58 B blockSize cont_deriv_norm_eq_lem_4 q.1 q.2.1 q.2.2)

end Arithmetic2.D
