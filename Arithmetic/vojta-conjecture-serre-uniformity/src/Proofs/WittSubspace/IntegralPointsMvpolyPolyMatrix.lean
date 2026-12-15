import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.WittSubspace.DMvpolyPolyDeriv
import Proofs.LinearRecurrence.DNatDegSum
import Proofs.CoreArithmetic.DMvpolyPolyEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial

namespace WittSubspaceNs570

variable {K : Type} [Field K]

theorem mvpoly_poly_matrix_eq_lem_72 (a N : ℕ) (G : K[X][X]) : mvpolyPolyMvpolyDef_344 (mvpolyPolyDef_1266 a N G) = G := by
  simp only [mvpolyPolyMvpolyDef_344, mvpolyPolyDef_1266, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem mvpoly_poly_deriv_lt_lem_30 (P : MvPolynomial (Fin 3) K) : derivative (mvpolyPolyMvpolyDef_344 P) = mvpolyPolyMvpolyDef_344 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_344]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_344, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_344, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem mvpoly_poly_deriv_eq_lem_12 (P : MvPolynomial (Fin 3) K) : D.matrix_det_sum_eq_lem (mvpolyPolyMvpolyDef_344 P) = mvpolyPolyMvpolyDef_344 (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_344, Polynomial.algebraMap_apply, D.deriv_coeff_lt_lem_12]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_344, map_add, D.poly_deriv_coeff_eq_lem_12] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_344, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.mvpoly_poly_deriv_eq_lem_42, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.deriv_abs_lt_lem, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem supp_coeff_mem_of_mvpoly_poly_lem_88 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyMvpolyDef_344 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyMvpolyDef_344, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_188 {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (wittSubspaceDef_888 a N) d) (hd : d = 2 * N * e) : D.ConvexMeasureNs1494 a e (mvpolyPolyMvpolyDef_344 P) := by
  rw [D.coeff_iff_lem_68]
  intro i j hij
  rw [supp_coeff_mem_of_mvpoly_poly_lem_88, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show wittSubspaceDef_888 a N 0 = 2 * N from rfl, show wittSubspaceDef_888 a N 1 = 2 * N * a from rfl, show wittSubspaceDef_888 a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem deriv_nat_deg_le_lem_8 {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (IsPolyCoeffNatDegLePred6 : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.ConvexMeasureNs1494 a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.ConvexMeasureNs1494 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.ConvexMeasureNs1494 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.core_arithmetic_eq_lem_22398 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.linear_recurrence_eq_lem_80 K a N (a * (N - 1)) G (derivative G) hm IsPolyCoeffNatDegLePred6 hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end WittSubspaceNs570

theorem witt_subspace_eq_lem_3254 : WittSubspaceNs570 := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have IsPolyCoeffNatDegLePred6 := hD.shape.deg
  have hN := hD.N2
  have hw : D.ConvexMeasureNs1494 a (a * N) G := by
    intro i hi
    have convexMeasureDef_912 : i ≤ N := IsPolyCoeffNatDegLePred6 ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
    exact_mod_cast h
  have h1 : mvpolyPolyMvpolyDef_344 (MvPolynomial.pderiv 1 (mvpolyPolyDef_1266 a N G)) = derivative G := by
    rw [← WittSubspaceNs570.mvpoly_poly_deriv_lt_lem_30, WittSubspaceNs570.mvpoly_poly_matrix_eq_lem_72]
  have h0 : mvpolyPolyMvpolyDef_344 (MvPolynomial.pderiv 0 (mvpolyPolyDef_1266 a N G)) = D.matrix_det_sum_eq_lem G := by
    rw [← WittSubspaceNs570.mvpoly_poly_deriv_eq_lem_12, WittSubspaceNs570.mvpoly_poly_matrix_eq_lem_72]
  have h2 := WittSubspaceNs570.mvpoly_poly_matrix_eq_lem_72 a N G
  have hX1 : mvpolyPolyMvpolyDef_344 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvpolyPolyMvpolyDef_344]
  have h_step_hyp_61424 : mvpolyPolyMvpolyDef_344 (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [mvpolyPolyMvpolyDef_344]
  refine ⟨D.matrixDerivCoeffDef_4 G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, IsPolyCoeffNatDegLePred6, hw, hirr, rfl, hD.ne, WittSubspaceNs570.deriv_nat_deg_le_lem_8 hm IsPolyCoeffNatDegLePred6 (by omega) hw,
    D.witt_subspace_prop_of_nat_deg_lem_10 D.core_arithmetic_eq_lem_22398 D.linear_recurrence_eq_lem_80 hm IsPolyCoeffNatDegLePred6 (by omega) hw,
    D.deriv_dvd_lem_14 G hm, ?_, ?_, ?_, ?_⟩
  · have := WittSubspaceNs570.witt_subspace_prop_of_mvpoly_poly_lem_188 (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [WittSubspaceNs570.mvpoly_poly_deriv_lt_lem_30, hC.discrDef_14 1]
    simp only [mvpolyPolyMvpolyDef_344] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [WittSubspaceNs570.mvpoly_poly_deriv_eq_lem_12, hC.discrDef_14 0]
    simp only [mvpolyPolyMvpolyDef_344] at h0 h2 h_step_hyp_61424 ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, h_step_hyp_61424, D.submoduleDef_184]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end Arithmetic2.IntegralPoints
