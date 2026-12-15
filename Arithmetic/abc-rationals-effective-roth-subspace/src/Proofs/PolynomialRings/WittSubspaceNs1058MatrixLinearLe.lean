import Proofs.CoreArithmetic.WittSubspaceNs1058

open MvPolynomial

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private lemma matrix_linear_le_lem_998 {x : ℤ} (hx : |x| ≤ 3) : Arithmetic2.artinGaloisDef x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold Arithmetic2.artinGaloisDef
  linarith

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1106 {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : ArtinGaloisNs60 k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_998 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma mvpoly_poly_coeff_le_lem_36 {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma mvpoly_poly_coeff_le_lem_146 (r : ℕ) (v : Fin 3)
    (a : MatrixLinearStruct354 r →₀ ℕ) : |(sum_eq_lem_32 r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (mvpoly_poly_coeff_le_lem_36 _ a).trans (by norm_num)
  · exact (mvpoly_poly_coeff_le_lem_36 _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (MatrixLinearStruct354 r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (MatrixLinearStruct354 r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (MatrixLinearStruct354 r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (MatrixLinearStruct354 r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [mvpoly_poly_coeff_le_lem_36 (Sum.inl 0 : MatrixLinearStruct354 r) a,
                                       mvpoly_poly_coeff_le_lem_36 (Sum.inl 1 : MatrixLinearStruct354 r) a])

private lemma mvpoly_poly_matrix_exists_lem (r : ℕ) (v : Fin 3) : (sum_eq_lem_32 r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [sum_eq_lem_32, totalDegree_X]
  · simp [sum_eq_lem_32, totalDegree_X]
  · simp only [sum_eq_lem_32, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma mvpoly_poly_prod_exists_lem (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (MatrixLinearStruct354 r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (MatrixLinearStruct354 r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma mvpoly_poly_tot_deg_le_lem_100 (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (MatrixLinearStruct354 r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (MatrixLinearStruct354 r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem polynomial_rings_le_lem_1620 : IsMatrixLinearLePred142 := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => polynomial_rings_prop_of_mvpoly_poly_lem_1106 hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((mvpoly_poly_matrix_exists_lem r v).trans schemes_curves_mem_lem_272) ?_)
    exact (mvpoly_poly_tot_deg_le_lem_100 r v).trans hk
  · obtain ⟨s, hs⟩ := mvpoly_poly_prod_exists_lem r v
    classical
    rw [mvpolyPolyAbsDef_2, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := mvpoly_poly_coeff_le_lem_146 r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1106 hQ' (by simpa [norm_iff_lem, totalDegree_X] using schemes_curves_mem_lem_272)
        fun a => (mvpoly_poly_coeff_le_lem_36 _ a).trans (by norm_num)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1106 hQ' (by simp [norm_iff_lem]) fun a => by
        classical
        simp only [norm_iff_lem, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1106 hQ' (by simp [norm_iff_lem]) fun a => by
        classical
        simp only [norm_iff_lem, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1106 hQ' ((mvpoly_poly_matrix_exists_lem r _).trans schemes_curves_mem_lem_272)
        fun a => (mvpoly_poly_coeff_le_lem_146 r _ a).trans (by norm_num)

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
