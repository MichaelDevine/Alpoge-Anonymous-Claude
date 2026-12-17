module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open MvPolynomial

namespace aux_sym_5167.aux_sym_10678.AuxNs2143

private theorem aux_le_lem_5394 (x : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

private theorem aux_eq_zero_lem_254 : aux_sym_5167.aux_sym_17 0 = 0 := by
  simp [aux_sym_5167.aux_sym_17]

private theorem log_le_lem_222 (x y : ℤ) : aux_sym_5167.aux_sym_17 (x - y) ≤ aux_sym_5167.aux_sym_17 x + aux_sym_5167.aux_sym_17 y + Real.log 2 := by
  unfold aux_sym_5167.aux_sym_17
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have aux_sym_6589 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have h_step_35581 : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem coeff_eq_zero_of_mvpoly_lem_3 {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem mvpoly_le_lem_110 {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem aux_lem_1876 : mvpolyDef_301 := by
  unfold mvpolyDef_301
  intro ι ι' e k k' Q J F a a' he h_step_38694 hF ha ha'
  unfold aux_sym_5167.AuxNs296 at hF ⊢
  obtain ⟨aux_sym_8921, hcoeff⟩ := hF
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have aux_sym_5952 : 0 ≤ J := by linarith
  have h_step_41736 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * aux_sym_5167.aux_sym_17 c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [aux_eq_zero_lem_254, mul_zero]
      exact aux_sym_5952
    · have h := hcoeff d
      push_cast at h
      exact h
  have h_step_13311 : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (mvpoly_le_lem_110 b)
      _ ≤ k' := by omega
  refine ⟨⟨h_step_13311 a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := h_step_41736 _ (coeff_eq_zero_of_mvpoly_lem_3 he F a m)
    have h2 := mul_nonneg h_step_17208 (aux_le_lem_5394 ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (h_step_13311 a ha) (h_step_13311 a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := h_step_41736 _ (coeff_eq_zero_of_mvpoly_lem_3 he F a m)
    have h2 := h_step_41736 _ (coeff_eq_zero_of_mvpoly_lem_3 he F a' m)
    have aux_sym_5417 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left aux_sym_5417 h_step_17208
    have h4 := mul_le_mul_of_nonneg_left (log_le_lem_222 ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) h_step_17208
    nlinarith

end aux_sym_5167.aux_sym_10678.AuxNs2143
