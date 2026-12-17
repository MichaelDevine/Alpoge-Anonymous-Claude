module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace FilterContinuousNs

theorem aux_le_lem_2001 (L a κ c : ℝ) (hL : 0 < L) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ ∀ x y : ℝ, |x - a * y ^ L| ≤ κ' * y ^ L → c' < y →
      |y - a ^ (-(1 / L)) * x ^ (1 / L)| ≤ κ * x ^ (1 / L) ∧ c < x := by
  have hcont : ContinuousAt (fun t : ℝ => t ^ (-(1 / L))) a :=
    Real.continuousAt_rpow_const _ _ (Or.inl ha.ne')
  obtain ⟨δ, hδ, aux_sym_5513⟩ := Metric.continuousAt_iff.mp hcont κ hκ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hL).eventually_gt_atTop (2 * |c| / a))
  refine ⟨min (a / 2) (δ / 2), max N 1, by positivity, by positivity, ?_⟩
  intro x y hx hy
  have hy0 : 0 < y := (lt_of_lt_of_le zero_lt_one (le_max_right N 1)).trans hy
  have hyL : 0 < y ^ L := Real.rpow_pos_of_pos hy0 L
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x / y ^ L := ⟨_, rfl⟩
  have hxt : x = t * y ^ L := by rw [ht, div_mul_cancel₀ _ hyL.ne']
  have aux_sym_7163 : |t - a| ≤ min (a / 2) (δ / 2) := by
    have e : |x - a * y ^ L| = |t - a| * y ^ L := by
      rw [hxt, ← sub_mul, abs_mul, abs_of_pos hyL]
    rw [e] at hx
    exact le_of_mul_le_mul_right hx hyL
  have h_step_9480 : min (a / 2) (δ / 2) ≤ a / 2 := min_le_left _ _
  have h_step_38926 : min (a / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have aux_sym_799 : a / 2 ≤ t := by
    have := (abs_le.mp aux_sym_7163).1
    linarith
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_18367 : 2 * |c| / a < y ^ L := hN y (le_trans (le_max_left _ _) hy.le)
  have hcx : c < x := by
    have h1 : a / 2 * y ^ L ≤ x := by
      rw [hxt]
      exact mul_le_mul_of_nonneg_right aux_sym_799 hyL.le
    have h2 : |c| < a / 2 * y ^ L := by
      rw [div_lt_iff₀ ha] at h_step_18367
      linarith
    linarith [le_abs_self c]
  refine ⟨?_, hcx⟩
  have aux_sym_5406 : x ^ (1 / L) = t ^ (1 / L) * y := by
    rw [hxt, Real.mul_rpow aux_sym_9449.le hyL.le, ← Real.rpow_mul hy0.le, mul_one_div_cancel hL.ne',
      Real.rpow_one]
  have hdist : dist t a < δ := by
    rw [Real.dist_eq]
    linarith
  have hg := aux_sym_5513 hdist
  rw [Real.dist_eq] at hg
  have htp : 0 < t ^ (1 / L) := Real.rpow_pos_of_pos aux_sym_9449 _
  have hinv : t ^ (-(1 / L)) * t ^ (1 / L) = 1 := by
    rw [Real.rpow_neg aux_sym_9449.le, inv_mul_cancel₀ htp.ne']
  have e : y - a ^ (-(1 / L)) * x ^ (1 / L) =
      (t ^ (-(1 / L)) - a ^ (-(1 / L))) * (t ^ (1 / L) * y) := by
    rw [aux_sym_5406]
    linear_combination (-y) * hinv
  rw [e, abs_mul, abs_of_pos (mul_pos htp hy0), aux_sym_5406]
  exact mul_le_mul_of_nonneg_right hg.le (mul_pos htp hy0).le

end FilterContinuousNs

theorem aux_sym_6192 : auxDef_4371 := by
  intro lam a κ c aux_sym_6910 ha hκ
  have hL : (0 : ℝ) < lam := by exact_mod_cast aux_sym_6910
  obtain ⟨κ', c', hκ', hc', h⟩ := FilterContinuousNs.aux_le_lem_2001 (lam : ℝ) a κ c hL ha hκ
  refine ⟨κ', c', hκ', hc', ?_⟩
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := h (z.1 : ℝ) (z.2 : ℝ) h1 h2
  change |((z.2 : ℚ) : ℝ) - a ^ (-(1 / (lam : ℝ))) * ((z.1 : ℚ) : ℝ) ^ (((1 / lam : ℚ)) : ℝ)| ≤
      κ * ((z.1 : ℚ) : ℝ) ^ (((1 / lam : ℚ)) : ℝ) ∧ c < ((z.1 : ℚ) : ℝ)
  rw [Rat.cast_div, Rat.cast_one]
  exact ⟨h3, h4⟩

end aux_sym_5167.AuxNs288.AuxNs4518
