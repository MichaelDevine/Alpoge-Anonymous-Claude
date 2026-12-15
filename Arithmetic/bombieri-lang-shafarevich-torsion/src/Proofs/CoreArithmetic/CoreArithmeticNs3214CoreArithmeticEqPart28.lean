import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

open Filter Topology Metric

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_18732 : IsNormLePred12 → IsContNormLePred := by
  intro ⟨s1, s2, witt_subspace_eq_lem_2272⟩ Ψ t₀ R c c0 co mvpoly_poly_ideal_mem_lem_34 t m
  rw [mem_ball_iff_norm] at m
  have a0 := norm_nonneg (t - t₀)
  have sq : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < (b ^ 2 - a ^ 2) ^ 2 := fun h l => pow_pos (sub_pos.2 (pow_lt_pow_left₀ l h two_ne_zero)) 2
  rw [le_div_iff₀ (sq a0 m)]
  rcases le_or_gt (Ψ t) 0 with z | z
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0.le z) (sq_nonneg _)).trans (by positivity)
  have matrix_linear_le_lem_368 : Continuous fun ρ : ℝ => c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 := by fun_prop
  refine le_of_tendsto ((matrix_linear_le_lem_368.tendsto R).mono_left (nhdsWithin_le_nhds (s := Set.Iio R))) (mem_of_superset (Ioo_mem_nhdsLT m) fun ρ ⟨l, u⟩ => ?_)
  have mvpolyPolyDef_574 : Continuous fun s : ℂ => (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := by fun_prop
  have tm : t ∈ closedBall t₀ ρ := mem_closedBall_iff_norm.2 l.le
  obtain ⟨s, matrix_linear_le_lem_2338, IsMatrixLinearLePred76⟩ := (isCompact_closedBall t₀ ρ).exists_isMaxOn (f := fun s => Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) ⟨t, tm⟩
    ((co.mono (closedBall_subset_ball u)).mul mvpolyPolyDef_574.continuousOn)
  have le : Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ Ψ s * (ρ ^ 2 - ‖s - t₀‖ ^ 2) ^ 2 := IsMatrixLinearLePred76 tm
  have mvpolyPolyIdealDef_138 := (mul_pos z (sq a0 l)).trans_le le
  have lt : ‖s - t₀‖ < ρ := (mem_closedBall_iff_norm.1 matrix_linear_le_lem_2338).lt_of_ne fun e => by
    rw [e, sub_self, zero_pow two_ne_zero, mul_zero] at mvpolyPolyIdealDef_138
    exact mvpolyPolyIdealDef_138.false
  have w := sq (norm_nonneg _) lt
  have k := s2 _ s _ (s1 _ _ s _ _ (mvpoly_poly_ideal_mem_lem_34 s (closedBall_subset_ball u matrix_linear_le_lem_2338) ((mul_pos_iff_of_pos_right w).1 mvpolyPolyIdealDef_138)) (witt_subspace_eq_lem_2272 t₀ s ρ lt))
    (IsMatrixLinearLePred76.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.2 lt)))
  have k' := (le_div_iff₀ w).1 (sub_nonpos.1 ((sub_eq_add_neg _ _).trans_le k))
  have r2 : ρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (a0.trans l.le) u.le 2
  have := mul_le_mul_of_nonneg_left le c0.le
  change c * Ψ t * (ρ ^ 2 - ‖t - t₀‖ ^ 2) ^ 2 ≤ 2 * R ^ 2
  linarith

end SmoothHypersurfaces.CoreArithmeticNs3214
