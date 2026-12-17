import Proofs.WittVector.WittMvpolyPoly53
import Proofs.Derivation.DerivationMvpolyPolyEq14
import Proofs.Polynomial.PolyMatrixFinsetNeZero
import Proofs.Polynomial.PolyFinsetCoeff3

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial

namespace AuxNs3426

variable {K : Type} [Field K]

theorem eq_of_poly_lem_277 (a N : ℕ) (G : K[X][X]) : mvpolyPolyAevalDef_20 (mvpolyPolySumDef_9 a N G) = G := by
  simp only [mvpolyPolyAevalDef_20, mvpolyPolySumDef_9, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem mvpoly_eq_lem_182 (P : MvPolynomial (Fin 3) K) : derivative (mvpolyPolyAevalDef_20 P) = mvpolyPolyAevalDef_20 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_20]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_20, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_20, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem mvpoly_eq_lem_15 (P : MvPolynomial (Fin 3) K) : D.aux_decl_179 (mvpolyPolyAevalDef_20 P) = mvpolyPolyAevalDef_20 (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_20, Polynomial.algebraMap_apply, D.eq_of_poly_lem_239]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_20, map_add, D.eq_of_poly_lem_206] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_20, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.eq_of_poly_lem_34, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.eq_of_poly_lem_228, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem coeff_sum_eq_of_mvpoly_lem_38 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyAevalDef_20 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyAevalDef_20, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem of_mvpoly_lem_252 {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (auxDef_11965 a N) d) (hd : d = 2 * N * e) : D.aux_sym_7418 a e (mvpolyPolyAevalDef_20 P) := by
  rw [D.aux_iff_lem_1556]
  intro i j hij
  rw [coeff_sum_eq_of_mvpoly_lem_38, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show auxDef_11965 a N 0 = 2 * N from rfl, show auxDef_11965 a N 1 = 2 * N * a from rfl, show auxDef_11965 a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem poly_norm_le_lem_2 {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (aux_sym_8921 : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.aux_sym_7418 a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.aux_sym_7418 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.aux_sym_7418 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.aux_lem_28977 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.aux_lem_2778 K a N (a * (N - 1)) G (derivative G) hm aux_sym_8921 hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end AuxNs3426

theorem aux_lem_30287 : AuxNs3426 := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have aux_sym_8921 := hD.shape.deg
  have hN := hD.N2
  have hw : D.aux_sym_7418 a (a * N) G := by
    intro i hi
    have aux_sym_11024 : i ≤ N := aux_sym_8921 ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
    exact_mod_cast h
  have h1 : mvpolyPolyAevalDef_20 (MvPolynomial.pderiv 1 (mvpolyPolySumDef_9 a N G)) = derivative G := by
    rw [← AuxNs3426.mvpoly_eq_lem_182, AuxNs3426.eq_of_poly_lem_277]
  have h0 : mvpolyPolyAevalDef_20 (MvPolynomial.pderiv 0 (mvpolyPolySumDef_9 a N G)) = D.aux_decl_179 G := by
    rw [← AuxNs3426.mvpoly_eq_lem_15, AuxNs3426.eq_of_poly_lem_277]
  have h2 := AuxNs3426.eq_of_poly_lem_277 a N G
  have hX1 : mvpolyPolyAevalDef_20 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvpolyPolyAevalDef_20]
  have h_step_54353 : mvpolyPolyAevalDef_20 (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [mvpolyPolyAevalDef_20]
  refine ⟨D.polyFinsetCoeffDef_6 G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, aux_sym_8921, hw, hirr, rfl, hD.ne, AuxNs3426.poly_norm_le_lem_2 hm aux_sym_8921 (by omega) hw,
    D.of_poly_lem_270 D.aux_lem_28977 D.aux_lem_2778 hm aux_sym_8921 (by omega) hw,
    D.poly_norm_lem_2 G hm, ?_, ?_, ?_, ?_⟩
  · have := AuxNs3426.of_mvpoly_lem_252 (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [AuxNs3426.mvpoly_eq_lem_182, hC.aux_sym_9486 1]
    simp only [mvpolyPolyAevalDef_20] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [AuxNs3426.mvpoly_eq_lem_15, hC.aux_sym_9486 0]
    simp only [mvpolyPolyAevalDef_20] at h0 h2 h_step_54353 ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, h_step_54353, D.aux_sym_5862]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end aux_sym_5167.AuxNs4750
