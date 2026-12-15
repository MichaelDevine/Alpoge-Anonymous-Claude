import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14

set_option autoImplicit false

open Filter Topology

theorem ProjectiveVarieties.core_arithmetic_eq_lem_6438 : ProjectiveVarieties.CoreArithmeticNs14 → ProjectiveVarieties.IsAbsExistsPred228 → ProjectiveVarieties.IsMatrixLinearFrequentlyPred2 → ProjectiveVarieties.IsContNormEventuallyPred → ProjectiveVarieties.IsMatrixLinearEventuallyPred10 := by
  classical
  intro _ polynomial_rings_eq_lem_2330 de matrix_linear_iff_lem_120 E _ _ p m A τ δ₀ δ y hb hr hδ ν hν φ φ'
  obtain ⟨B, c, WittSubspaceNs1172, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330 ℂ E p m A τ δ₀ δ y hb hr hδ
  replace de := de ℂ E p m A τ δ₀ δ y hb hr hδ
  obtain ⟨f, g, matrixLinearDef_936, h⟩ := matrix_linear_iff_lem_120 E p m A τ δ₀ δ y hb hr hδ (fun _ => 1) (fun ψ => if ν ψ = ν φ' then 1 else 0) 2 0 ⟨φ, one_pos⟩
    (fun ψ R _ _ => ⟨zero_le_one, by split_ifs <;> norm_num⟩) fun U Φ hU w hw => ⟨continuousAt_const,
      fun z => absurd z one_ne_zero, fun _ => ⟨(analyticAt_const (v := if ν (Φ w) = ν φ' then (1 : ℂ) else 0)).congr
        ((hν U Φ hU w hw).mono fun w' e => by simp only [e]), fun _ => ⟨fun _ => 0, 0, analyticAt_const, by simp, by simp⟩⟩⟩
  have sum_ne_zero_of_abs_lem : ∀ ψ : A →ₐ[ℂ] ℂ, ∃ ψ' : A →ₐ[ℂ] ℂ, ψ' g ≠ 0 ∧ ν ψ' = ν ψ := fun ψ => by
    have s0 : 0 ≤ ∑ i, ‖ψ (y i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨Φ, h1, h2, -⟩ := polynomial_rings_eq_lem_2330 ψ (1 + ∑ i, ‖ψ (y i)‖) (le_add_of_nonneg_right s0) fun i =>
      (Finset.single_le_sum (f := fun i => ‖ψ (y i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have mem := Metric.mem_ball_self (x := fun i => ψ (τ i)) (ε := (B * (1 + ∑ i, ‖ψ (y i)‖) ^ c)⁻¹) (by positivity)
    obtain ⟨w, h3, h4⟩ := (((de g matrixLinearDef_936).2 _ Φ h1 _ mem).and_eventually (hν _ Φ h1 _ mem)).exists
    exact ⟨Φ w, h3, h4.trans (congrArg ν h2)⟩
  obtain ⟨ψ, a1, a2⟩ := sum_ne_zero_of_abs_lem φ
  obtain ⟨ψ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sum_ne_zero_of_abs_lem φ'
  by_contra ne
  have c1 : (0 : ℂ) = ψ f / ψ g := (if_neg fun w => ne (a2.symm.trans w)).symm.trans (h ψ a1).2
  have c2 : (1 : ℂ) = ψ' f / ψ' g := (if_pos polynomial_rings_eq_lem_4406).symm.trans (h ψ' mvpoly_poly_eq_lem_1986).2
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun w => by simp [w] at c2
  have f1 : f - g ≠ 0 := fun w => by
    rw [sub_eq_zero.1 w, div_self a1] at c1
    exact zero_ne_one c1
  obtain ⟨χ, hχ⟩ := (de _ (mul_ne_zero (mul_ne_zero linear_recurrence_eq_lem_96 f1) matrixLinearDef_936)).1
  rw [map_mul, map_mul, map_sub] at hχ
  have d := right_ne_zero_of_mul hχ
  have matrix_linear_eq_lem_12938 : (if ν χ = ν φ' then (1 : ℂ) else 0) = χ f / χ g := (h χ d).2
  rw [eq_div_iff d] at matrix_linear_eq_lem_12938
  refine left_ne_zero_of_mul hχ ?_
  rw [← matrix_linear_eq_lem_12938]
  split_ifs <;> ring
