import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

namespace aux_sym_2859

private lemma norm_eq_lem_101 (x : ℝ) : ‖aux_sym_2758 x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [aux_sym_2758, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_le_of_matrix_complex_lem {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖aux_sym_1065 E y f p‖ ≤ β := by
  rw [aux_sym_1065, norm_mul, norm_eq_lem_101, one_mul]
  exact hb _

private lemma complex_eq_of_matrix_lem_23 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : aux_sym_13 J (t : ℂ) w = t • w := by
  simp [aux_sym_13]

theorem aux_lem_21826 : aux_sym_10 → aux_sym_8971 := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => aux_sym_1065 E (q + (⌊t⌋ : ℝ) • w) f (aux_sym_13 J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_step_55963 : Differentiable ℂ F := hF ▸ hf.aux_sym_6188 (q + (⌊t⌋ : ℝ) • w) w
  have h_step_9688 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * aux_sym_1914 E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (norm_le_of_matrix_complex_lem E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : aux_sym_13 J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← complex_eq_of_matrix_lem_23 J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, aux_sym_1065, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (aux_sym_1914 E J w) hs h_step_55963 h_step_9688 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have h_step_14620 : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * aux_sym_1914 E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [complex_eq_of_matrix_lem_23, aux_sym_1065, hp, norm_mul, norm_eq_lem_101, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h_step_14620] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end aux_sym_2859
