import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.PolynomialRings.PolynomialRingsNs842Ext

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs842
open MvPolynomial PureShimuraBounds.K PolynomialRingsNs274 PureShimura PureShimura.Z PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem polynomial_rings_eq_lem_3938 (f1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (polynomial_rings_eq_lem_3196 : IsCoeffNatDegTotDegExistsPred) (polynomial_rings_le_lem_306 : IsIdealAbsMemPred) : IsMvpolyPolyCardExistsPred22 := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ AlgebraicNumbers η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : IsArtinGaloisEqPred1512 (A 12 R) fun y => y ∈ IsArtinGaloisLtPred22 η := artin_galois_le_lem_1798 (polynomial_rings_mem_of_mvpoly_poly_lem_78 (polynomial_rings_le_lem_736 o (matrix_linear_le_lem_576 11 R)) (n.trans (matrix_linear_le_lem_576 11 R)) (polynomial_rings_le_lem_306 s κ η I R o n pre)) (core_arithmetic_eq_lem_4466 11 R).ge
  have l := matrix_linear_le_lem_576 1 R
  have l' := matrix_linear_le_lem_576 21 R
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun t => (h t).2.elim fun Q => polynomial_rings_eq_lem_3196 s κ η I (A 1 R) (polynomial_rings_le_lem_736 o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (polyDef_8 (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (mono_eq_lem_66 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, mono_eq_lem_66]; exact core_arithmetic_le_lem_4240 (by omega) R
  replace v := artin_galois_le_lem_1798 v (core_arithmetic_le_lem_4240 (show 12 ≤ 21 by omega) R)
  rw [e] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [matrix_linear_ne_zero_lem_334 t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ IsArtinGaloisLtPred22 η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, IsSumMvpolyPolyEqZeroPred (fun y => y ∈ IsArtinGaloisLtPred22 η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (witt_subspace_eq_lem_336 t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (witt_subspace_eq_lem_336 t).1 (core_arithmetic_exists_lem_182 t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, core_arithmetic_le_lem_1694, y2⟩, H⟩ := matrix_linear_prop_of_matrix_lem (polynomial_rings_le_lem_736 o l') (n.trans l') (hτ.trans l') v (fun t => mvpoly_poly_inj_le_lem (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', mvpoly_poly_inj_le_lem p1 k, mvpoly_poly_inj_le_lem p2 k, fun m => y2 (by have := core_arithmetic_le_lem_1694 _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (abs_le_lem_52 (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((matrix_linear_le_lem_576 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact mvpoly_poly_inj_le_lem (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact mvpoly_poly_le_lem_318 (Int.cast_one (R := ℂ) ▸ polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 w)

end PureShimuraBounds.Z.PolynomialRingsNs842
