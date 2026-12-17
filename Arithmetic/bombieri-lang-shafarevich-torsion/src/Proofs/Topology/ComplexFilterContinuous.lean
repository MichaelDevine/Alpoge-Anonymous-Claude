import Proofs.MvPolynomial.MvpolyMatrixDet55

open Filter Topology Metric

namespace aux_sym_4033.aux_sym_8701

theorem aux_lem_24328 : complexNormDef_11 → complexContinuousDistDef := by
  intro ⟨s1, s2, aux_sym_7098⟩ Ψ t₀ R c c0 co aux_sym_6786 t m
  rw [mem_ball_iff_norm] at m
  have a0 := norm_nonneg (t - t₀)
  have sq : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < (b ^ 2 - a ^ 2) ^ 2 := fun h l => pow_pos (sub_pos.2 (pow_lt_pow_left₀ l h two_ne_zero)) 2
  rw [le_div_iff₀ (sq a0 m)]
  rcases le_or_gt (Ψ t) 0 with z | z
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le z) (sq_nonneg _)).trans (by positivity)
  have aux_sym_1771 : Continuous fun ρ : ℝ => c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 := by fun_prop
  refine le_of_tendsto ((aux_sym_1771.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) (mem_of_superset (Ioo_mem_nhdsLT m) fun ρ ⟨l, u⟩ => ?_)
  have aux_sym_4323 : Continuous fun s : ℂ => (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := by fun_prop
  have tm : t ∈ closedBall t₀ ρ := mem_closedBall_iff_norm.2 l.le
  obtain ⟨s, aux_sym_10448, aux_sym_4537⟩ := (isCompact_closedBall t₀ ρ).exists_isMaxOn (f := fun s => Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) ⟨t, tm⟩
    ((co.mono (closedBall_subset_ball u)).mul aux_sym_4323.continuousOn)
  have le : Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := aux_sym_4537 tm
  have aux_sym_6886 := (mul_pos z (sq a0 l)).trans_le le
  have lt : ‖s - t₀‖ < ρ := (mem_closedBall_iff_norm.1 aux_sym_10448).lt_of_ne fun e => by
    rw [e, sub_self, zero_pow two_ne_zero, mul_zero] at aux_sym_6886
    exact aux_sym_6886.false
  have w := sq (norm_nonneg _) lt
  have k := s2 _ s _ (s1 _ _ s _ _ (aux_sym_6786 s (closedBall_subset_ball u aux_sym_10448) ((mul_pos_iff_of_pos_right w).1 aux_sym_6886)) (aux_sym_7098 t₀ s ρ lt))
    (aux_sym_4537.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.2 lt)))
  have k' := (le_div_iff₀ w).1 (sub_nonpos.1 ((sub_eq_add_neg _ _).trans_le k))
  have r2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (a0.trans l.le) u.le 2
  have := mul_le_mul_of_nonneg_left le c0.le
  change c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ 2 * R ^ 2
  linarith

end aux_sym_4033.aux_sym_8701
