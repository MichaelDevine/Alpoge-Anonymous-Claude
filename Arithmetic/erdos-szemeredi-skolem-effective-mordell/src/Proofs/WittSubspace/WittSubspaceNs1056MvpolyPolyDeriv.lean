module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem mvpoly_poly_deriv_eq_lem_8 {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (Arithmetic2.Roth.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic2.Roth.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem mvpoly_poly_deriv_eq_lem_132 (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Ψ δ) :
    (a : MatrixLinearNs1918 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + (b : MatrixLinearNs1918 p) * X 1 ^ p * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p =
      (δ : MatrixLinearNs1918 p) * mvpolyPolyMvpolyDef_204 p Ψ ^ p := by
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p)).injective p
  have hn : ∀ n : ℕ, (n : MatrixLinearNs1918 p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (mvpolyPolyMvpolyDef_204 p Ψ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [mvpolyPolyMvpolyDef_204, coeff_map, h0, map_zero]
  calc (a : MatrixLinearNs1918 p) * X 0 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p + (b : MatrixLinearNs1918 p) * X 1 ^ p * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p
      = ((a : MatrixLinearNs1918 p) * X 0 * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) + (b : MatrixLinearNs1918 p) * X 1 * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : MatrixLinearNs1918 p) * mvpolyPolyMvpolyDef_204 p Ψ) ^ p := by rw [mvpoly_poly_deriv_eq_lem_8 a b δ _ hf]
    _ = (δ : MatrixLinearNs1918 p) * mvpolyPolyMvpolyDef_204 p Ψ ^ p := by rw [mul_pow, hn]

theorem witt_subspace_eq_of_prime_lem_108 (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (IsNormLePred22 i 0) := by
  simp [lo]

theorem witt_subspace_eq_lem_1714 (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) (h_step_hyp_4980 : IsMvpolyPolyDerivEqPred) : IsMvpolyPolyWeightedHomogEqPred := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (mvpoly_poly_deriv_eq_lem_132 p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, witt_subspace_eq_of_prime_lem_108] at hE
  rw [h_step_hyp_4980 p Ψ, h_step_hyp_43056 p Ψ]
  simp only [IsCoreArithmeticEqPred10, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80, MatrixLinearNs2518, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, witt_subspace_eq_of_prime_lem_108]
  constructor
  · linear_combination (-(X (IsNormLePred22 1 1) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4)) * hE
  · linear_combination (-(X (IsNormLePred22 0 1) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4)) * hE

end Arithmetic2.Roth.WittSubspaceNs1056
