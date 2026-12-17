module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem mvpoly_lem_21 {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [aux_sym_5167.AuxNs191.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem mvpoly_lem_131 (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Ψ δ) :
    (a : aux_sym_7579 p) * X 0 ^ p * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + (b : aux_sym_7579 p) * X 1 ^ p * pderiv 1 (mvpolyDef_159 p Ψ) ^ p =
      (δ : aux_sym_7579 p) * mvpolyDef_159 p Ψ ^ p := by
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (algebraMap (aux_sym_7328 p) (aux_sym_7579 p)).injective p
  have hn : ∀ n : ℕ, (n : aux_sym_7579 p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (mvpolyDef_159 p Ψ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [mvpolyDef_159, coeff_map, h0, map_zero]
  calc (a : aux_sym_7579 p) * X 0 ^ p * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + (b : aux_sym_7579 p) * X 1 ^ p * pderiv 1 (mvpolyDef_159 p Ψ) ^ p
      = ((a : aux_sym_7579 p) * X 0 * pderiv 0 (mvpolyDef_159 p Ψ) + (b : aux_sym_7579 p) * X 1 * pderiv 1 (mvpolyDef_159 p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : aux_sym_7579 p) * mvpolyDef_159 p Ψ) ^ p := by rw [mvpoly_lem_21 a b δ _ hf]
    _ = (δ : aux_sym_7579 p) * mvpolyDef_159 p Ψ ^ p := by rw [mul_pow, hn]

theorem aux_eq_lem_13036 (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (aux_sym_3836 i 0) := by
  simp [lo]

theorem aux_lem_15987 (h_step_38021 : mvpolyPrimeCoeffDef_11) (h_step_4389 : mvpolyPrimeCoeffDef_4) : mvpolyPrimeCoeffDef_3 := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (mvpoly_lem_131 p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, aux_eq_lem_13036] at hE
  rw [h_step_4389 p Ψ, h_step_38021 p Ψ]
  simp only [aux_sym_240, mvpolyPolyDef_21, mvpolyPolyDef_38, aux_sym_9454, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, aux_eq_lem_13036]
  constructor
  · linear_combination (-(X (aux_sym_3836 1 1) : AuxStruct4 (aux_sym_7328 p) aux_decl_560)) * hE
  · linear_combination (-(X (aux_sym_3836 0 1) : AuxStruct4 (aux_sym_7328 p) aux_decl_560)) * hE

end aux_sym_5167.AuxNs191.aux_sym_9507
