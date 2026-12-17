module
public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private theorem aeval_eq_of_derivation_lem_3 {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (x : Fin 2 → K) (f : MvPolynomial (Fin 2) ℤ) :
    D (aeval x f) = ∑ i, aeval x (pderiv i f) * D (x i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases i <;> simp [Fin.sum_univ_two, pderiv_X] <;> ring

private theorem mvpoly_lem_292 {p : ℕ} (hp : p.Prime) (i : Fin 2) :
    pderiv i (aux_decl_454 p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      (X 0 + X 1) ^ (p - 1) - X i ^ (p - 1) := by
  have h := congrArg (pderiv i) (eq_of_prime_lem_19 hp (X 0 : MvPolynomial (Fin 2) ℤ) (X 1))
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine mul_left_cancel₀ hp0 ?_
  fin_cases i <;> simp [pderiv_X, Derivation.leibniz] at h <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linear_combination -h

theorem aux_lem_5735 : derivationPrimeDef_5 := by
  intro p hp R K _ _ _ D a b
  have h := aux_eq_lem_5860 (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K).toRingHom
    (X 0) (X 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [← h, aeval_eq_of_derivation_lem_3, Fin.sum_univ_two, mvpoly_lem_292 hp, mvpoly_lem_292 hp]
  simp
  ring

end aux_sym_5167.aux_sym_6953.AuxNs60
