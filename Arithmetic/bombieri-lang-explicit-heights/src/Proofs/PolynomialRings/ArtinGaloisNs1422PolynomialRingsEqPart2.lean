module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace PolynomialRingsNs126

theorem polynomial_rings_eq_of_mvpoly_poly_lem_228 {K L : Type} [Field K] [Field L] [Algebra K L] {q : ℕ}
    (f : MvPolynomial (Fin (q + 1)) K) (t : Fin q → L) (T : L) :
    ((finSuccEquiv K q f).map (aeval t).toRingHom).eval T = aeval (Fin.cons T t) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [finSuccEquiv_apply]
  | add p r hp hr => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_zero, Polynomial.map_X,
        Polynomial.eval_X, aeval_X, Fin.cons_zero]
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_succ, Polynomial.map_C,
        Polynomial.eval_C, aeval_X, Fin.cons_succ]
      exact congrArg _ (aeval_X t j)

theorem nat_deg_le_of_mvpoly_poly_lem_22 {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  by_cases h0 : f = 0
  · simp [h0]
  rw [Polynomial.natDegree_le_iff_degree_le, degree_finSuccEquiv h0, ← hf.totalDegree h0]
  exact_mod_cast degreeOf_le_totalDegree f 0

theorem coeff_eq_of_mvpoly_poly_lem_364 {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) : (finSuccEquiv K q f).coeff m = 1 := by
  ext s
  rw [finSuccEquiv_coeff_coeff, coeff_one]
  by_cases hs : s = 0
  · subst hs
    simp [Finsupp.cons_zero_eq_single_zero, h1]
  · rw [ite_eq_right_iff.2 (fun h => absurd h.symm hs)]
    by_contra coeff_ne_zero_of_val_lem
    have hw := hf coeff_ne_zero_of_val_lem
    rw [show (Finsupp.weight (1 : Fin (q + 1) → ℕ)) = Finsupp.degree from Finsupp.degree_eq_weight_one.symm,
      Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hw
    simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hw
    have hpos : 0 < ∑ i, s i := by
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra core_arithmetic_eq_lem_7230
        exact hs (Finsupp.ext fun i => not_not.1 fun h => core_arithmetic_eq_lem_7230 ⟨i, h⟩)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (by simp) (Finset.mem_univ i))
    omega

end PolynomialRingsNs126

open PolynomialRingsNs126 in
theorem mvpoly_poly_eq_lem_1342 : PolynomialRingsNs126 := by
  intro K L _ _ _ _ q m f g hm hf hf1 hg t ht
  set φ : MvPolynomial (Fin q) K →+* L := (aeval t).toRingHom with hφ
  have h_eq_hyp_1120 : (finSuccEquiv K q f).Monic := by
    have hc := coeff_eq_of_mvpoly_poly_lem_364 hf hf1
    have hd : (finSuccEquiv K q f).natDegree = m :=
      le_antisymm (nat_deg_le_of_mvpoly_poly_lem_22 hf)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
  have h_diff_hyp_104 : ((finSuccEquiv K q f).map φ).natDegree = m := by
    rw [h_eq_hyp_1120.natDegree_map]
    exact le_antisymm (nat_deg_le_of_mvpoly_poly_lem_22 hf)
      (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_eq_of_mvpoly_poly_lem_364 hf hf1]; exact one_ne_zero))
  have h_step_hyp_14124 : ((finSuccEquiv K q f).map φ).Monic := h_eq_hyp_1120.map φ
  have h_eq_hyp_7670 : ((finSuccEquiv K q g).map φ).natDegree ≤ m :=
    (Polynomial.natDegree_map_le).trans (nat_deg_le_of_mvpoly_poly_lem_22 hg)
  have hres : ((finSuccEquiv K q f).map φ).resultant ((finSuccEquiv K q g).map φ)
      ((finSuccEquiv K q f).map φ).natDegree m = 0 := by
    rw [h_diff_hyp_104, Polynomial.resultant_map_map]
    exact ht
  rw [Polynomial.resultant_eq_prod_eval _ _ _ h_eq_hyp_7670 (IsAlgClosed.splits _), h_step_hyp_14124.leadingCoeff, one_pow,
    one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hres
  obtain ⟨T, hT, h_step_hyp_8726⟩ := hres
  refine ⟨T, ?_, ?_⟩
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_228]
    exact ((Polynomial.mem_roots h_step_hyp_14124.ne_zero).1 hT)
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_228]
    exact h_step_hyp_8726

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
