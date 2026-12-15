import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790

private lemma exp_norm_eq_lem_42 (x : ℝ) : ‖complexAnalyticDef_42 x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [complexAnalyticDef_42, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_le_of_matrix_lem_4 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖SchemesCurvesNs116 E y f p‖ ≤ β := by
  rw [SchemesCurvesNs116, norm_mul, exp_norm_eq_lem_42, one_mul]
  exact hb _

private lemma core_arithmetic_eq_of_matrix_lem_186 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : core_arithmetic_le_lem J (t : ℂ) w = t • w := by
  simp [core_arithmetic_le_lem]

theorem norm_exists_lem_150 : MatrixLinearNs2 → MatrixLinearNs2338 := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => SchemesCurvesNs116 E (q + (⌊t⌋ : ℝ) • w) f (core_arithmetic_le_lem J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_diff_hyp_104 : Differentiable ℂ F := hF ▸ hf.artinGaloisDef_934 (q + (⌊t⌋ : ℝ) • w) w
  have h_step_hyp_11026 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * matrixNormSumDef E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (norm_le_of_matrix_lem_4 E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : core_arithmetic_le_lem J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← core_arithmetic_eq_of_matrix_lem_186 J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, SchemesCurvesNs116, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (matrixNormSumDef E J w) hs h_diff_hyp_104 h_step_hyp_11026 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have h_has_deriv_hyp_4 : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * matrixNormSumDef E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [core_arithmetic_eq_of_matrix_lem_186, SchemesCurvesNs116, hp, norm_mul, exp_norm_eq_lem_42, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h_has_deriv_hyp_4] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end MatrixLinearNs790
