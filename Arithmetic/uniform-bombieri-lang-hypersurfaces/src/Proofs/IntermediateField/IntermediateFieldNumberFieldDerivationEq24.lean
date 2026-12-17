import Proofs.General.AuxModule88
import Proofs.General.AuxModule83
import Proofs.Galois.GaloisIntermediateFieldValuationEq
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq6
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq8
import Proofs.NumberField.NumberFieldPlaceValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace aux_sym_10004.aux_sym_10866
open MvPolynomial NumberField Filter IntermediateField aux_sym_10583 AuxNs
open aux_sym_1217.aux_sym_7037 (aux_sym_388)
theorem mvpoly_aeval_eq_lem_70 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

section
open Module aux_sym_1217.aux_sym_7037
end

variable {Ω : Type} [Field Ω]
theorem aux_decl_49 {R τ : Type} [CommRing R] [Algebra R Ω] [Fintype τ] (D : Derivation R Ω Ω) (ξ : τ → Ω)
    (P : MvPolynomial τ ℤ) : D (aeval ξ P) = ∑ l, D (ξ l) * aeval ξ (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [algHom_C, eq_intCast (algebraMap ℤ Ω), Derivation.map_intCast]
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have := mvpoly_aeval_eq_lem_70 ξ (fun l => D (ξ l)) k (aeval ξ p)
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm (aeval ξ p), this, mul_left_comm (ξ k)]
    exact add_comm _ _

end aux_sym_10004.aux_sym_10866
