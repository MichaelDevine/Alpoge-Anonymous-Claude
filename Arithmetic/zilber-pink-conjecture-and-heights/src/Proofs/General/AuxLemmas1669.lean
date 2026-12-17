import Proofs.MvPolynomial.MvpolyMatrixDet215
import Proofs.MvPolynomial.MvpolyPolyMatrix230

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671
def auxDef_3471 (F : ℕ → ℕ) := AuxNs1431 F fun D R b => ∀ x ∈ D.X, ∀ a : aux_sym_3583 D.n ℤ, aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) → (∀ i, |a i| ≤ R) → ∃ G q m, aux_sym_2639.AuxNs4721 D a b G q m
end aux_sym_4729.aux_sym_3388
