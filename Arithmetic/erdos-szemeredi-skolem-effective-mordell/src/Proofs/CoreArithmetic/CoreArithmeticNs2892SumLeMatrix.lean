module

public import Proofs.CoreArithmetic.CoreArithmeticNs2892ConvexMeasure14

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R}

theorem sum_le_of_matrix_lem_26 {n X m IsMatrixLinearExistsPred212 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * IsMatrixLinearExistsPred212 * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * IsMatrixLinearExistsPred212 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * IsMatrixLinearExistsPred212 * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * IsMatrixLinearExistsPred212 * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem core_arithmetic_le_lem_438 {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134) (x z z' : S.X) :
    v.convexMeasureDef_398 x (v.ν z) - v.convexMeasureDef_398 x (v.ν z') ≤ norm_integral_eq_of_measurable_lem x * dist z z' := by
  have zero : ∀ p, v.convexMeasureDef_398 0 p = 0 := fun p => by simpa [ConvexMeasureNs1358.zero_smul'] using h.convex_measure_eq_lem_1024 0 x p
  have := h.core_arithmetic_le_lem_1526 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.prop_fld_1490 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem matrix_linear_eq_lem_192 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (coeff_ne_zero_of_val_lem : α ≠ γ) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let IsMatrixLinearExistsPred212 := dist z₀ (S.convex_measure_le_lem_8 a z₀)
    let m := mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) ≤ IsMatrixLinearExistsPred212 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (norm_integral_eq_of_measurable_lem z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z₀) ≤
        𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν z₀) := by
  intro z₀ IsMatrixLinearExistsPred212 m
  obtain ⟨F⟩ := S.matrix_linear_nonempty_of_log_inj_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz w (zmod_eq_of_inj_lem_24 k) a
  rw [zmod_eq_lem_400] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, sum_ne_zero_of_abs_lem⟩ := S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem k.succ_pos (zmod_eq_of_inj_lem_24 k) hw 𝔭.sumDef_10 (den 𝔭)
    (coprime_eventually_lem_4 h_step_hyp_14842).1 (coprime_eventually_lem_4 h_step_hyp_14842).2 (coprime_eventually_lem_6 h_step_hyp_14842 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendsto_log_eq_lem_6 h_step_hyp_14842).2
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := S.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_14842
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast sum_ne_zero_of_abs_lem, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (core_arithmetic_le_lem_3308 F h_step_hyp_14842 hy e) pos.le
  have convexMeasureDef_116 := mul_le_mul_of_nonneg_left (sum_le_of_matrix_lem_26 k.cast_nonneg lower) depth
  have move : (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.convex_measure_le_lem_8 a z₀)) / (k + 1) ≤
      (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν z₀) / (k + 1) + IsMatrixLinearExistsPred212 * norm_integral_eq_of_measurable_lem z₀ := by
    have IsSumZmodLePred8 := core_arithmetic_le_lem_438 witt_subspace_eq_of_mvpoly_poly_lem_350 x (S.convex_measure_le_lem_8 a z₀) z₀
    rw [dist_comm] at IsSumZmodLePred8
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ IsMatrixLinearExistsPred212)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have combinatorics_graph_eq_of_matrix_lem_96 := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * (𝔭.depth R * norm_integral_eq_of_measurable_lem z₀ * norm_integral_eq_of_measurable_lem x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((norm_integral_eq_of_measurable_lem x ^ 2 - k * (norm_integral_eq_of_measurable_lem z₀ * norm_integral_eq_of_measurable_lem x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.convex_measure_eq_lem_1554, witt_subspace_eq_of_mvpoly_poly_lem_350.convex_measure_eq_lem_1024]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
