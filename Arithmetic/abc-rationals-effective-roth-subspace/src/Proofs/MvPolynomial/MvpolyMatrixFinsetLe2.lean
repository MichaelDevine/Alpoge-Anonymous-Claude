import Proofs.General.AuxModule143

open MvPolynomial

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

private lemma aux_le_lem_4294 {x : ℤ} (hx : |x| ≤ 3) : aux_sym_5167.aux_sym_17 x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold aux_sym_5167.aux_sym_17
  linarith

private lemma of_mvpoly_coeff_lem_14 {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : AuxNs296 k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (aux_le_lem_4294 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma mvpoly_coeff_le_lem_13 {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma coeff_le_lem_50 (r : ℕ) (v : Fin 3)
    (a : auxDef_13443 r →₀ ℕ) : |(aux_sym_198 r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (mvpoly_coeff_le_lem_13 _ a).trans (by norm_num)
  · exact (mvpoly_coeff_le_lem_13 _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (auxDef_13443 r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (auxDef_13443 r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (auxDef_13443 r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (auxDef_13443 r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [mvpoly_coeff_le_lem_13 (Sum.inl 0 : auxDef_13443 r) a,
                                       mvpoly_coeff_le_lem_13 (Sum.inl 1 : auxDef_13443 r) a])

private lemma mvpoly_le_lem_53 (r : ℕ) (v : Fin 3) : (aux_sym_198 r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [aux_sym_198, totalDegree_X]
  · simp [aux_sym_198, totalDegree_X]
  · simp only [aux_sym_198, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma mvpoly_prod_lem_2 (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (auxDef_13443 r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (auxDef_13443 r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma mvpoly_prod_le_lem_2 (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (auxDef_13443 r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (auxDef_13443 r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem aux_lem_27459 : auxDef_12640 := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have aux_sym_6640 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => of_mvpoly_coeff_lem_14 hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((mvpoly_le_lem_53 r v).trans aux_sym_6640) ?_)
    exact (mvpoly_prod_le_lem_2 r v).trans hk
  · obtain ⟨s, hs⟩ := mvpoly_prod_lem_2 r v
    classical
    rw [aux_sym_282, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := coeff_le_lem_50 r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact of_mvpoly_coeff_lem_14 hQ' (by simpa [aux_sym_195, totalDegree_X] using aux_sym_6640)
        fun a => (mvpoly_coeff_le_lem_13 _ a).trans (by norm_num)
    · exact of_mvpoly_coeff_lem_14 hQ' (by simp [aux_sym_195]) fun a => by
        classical
        simp only [aux_sym_195, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact of_mvpoly_coeff_lem_14 hQ' (by simp [aux_sym_195]) fun a => by
        classical
        simp only [aux_sym_195, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact of_mvpoly_coeff_lem_14 hQ' ((mvpoly_le_lem_53 r _).trans aux_sym_6640)
        fun a => (coeff_le_lem_50 r _ a).trans (by norm_num)

end aux_sym_4781.AuxNs2032.AuxNs5978
