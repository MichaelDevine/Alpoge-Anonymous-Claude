module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2892ConvexMeasure14

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R}

theorem sum_le_of_matrix_lem_26 {n X m IsMatrixLinearExistsPred212 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * IsMatrixLinearExistsPred212 * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * IsMatrixLinearExistsPred212 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem core_arithmetic_le_lem_438 {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134) (x z z' : S.X) :
    v.convexMeasureDef_398 x (v.ν z) - v.convexMeasureDef_398 x (v.ν z') ≤ norm_integral_eq_of_measurable_lem x * dist z z' := by
  have zero : ∀ p, v.convexMeasureDef_398 0 p = 0 := fun p => by
    simpa [ConvexMeasureNs1358.zero_smul'] using h.convex_measure_eq_lem_1024 0 x p
  have IsSumZmodLePred8 := h.core_arithmetic_le_lem_1526 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at IsSumZmodLePred8
  exact IsSumZmodLePred8.trans (mul_le_mul_of_nonneg_left (h.prop_fld_1490 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem matrix_linear_eq_lem_192 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (coeff_ne_zero_of_val_lem : α ≠ γ) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R)
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ submoduleZmodSubmoduleDef,
        R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let IsMatrixLinearExistsPred212 := dist z₀ (S.convex_measure_le_lem_8 a z₀)
    let m := mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) ≤ IsMatrixLinearExistsPred212 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (norm_integral_eq_of_measurable_lem z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * IsMatrixLinearExistsPred212 *
          norm_integral_eq_of_measurable_lem z₀) ≤
        𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.matrix_linear_nonempty_of_log_inj_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz w (zmod_eq_of_inj_lem_24 k) a
  have hL' : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (den 𝔭 • Z α + 𝔭.sumDef_10 • Z γ) submoduleZmodSubmoduleDef := by simpa only [zmod_eq_lem_400] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, sum_ne_zero_of_abs_lem⟩ :=
      S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem k.succ_pos (zmod_eq_of_inj_lem_24 k) hw
    𝔭.sumDef_10 (den 𝔭) (coprime_eventually_lem_4 h_step_hyp_14842).1 (coprime_eventually_lem_4 h_step_hyp_14842).2 (coprime_eventually_lem_6 h_step_hyp_14842 k) hL'
  have node := core_arithmetic_le_lem_3308 F h_step_hyp_14842 rep fibre
  have IsSumZmodLePred8 := core_arithmetic_le_lem_438 (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_14842) x (S.convex_measure_le_lem_8 a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at IsSumZmodLePred8
  have hd : 0 ≤ 𝔭.depth R := (tendsto_log_eq_lem_6 h_step_hyp_14842).2
  push_cast at lower upper
  have convexMeasureDef_116 := mul_le_mul_of_nonneg_left (sum_le_of_matrix_lem_26 (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [zmod_eq_lem_400]; simpa only [Nat.cast_add,
      Nat.cast_one] using sum_ne_zero_of_abs_lem, ?_⟩
  rw [S.convex_measure_eq_lem_1554, (S.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_14842).convex_measure_eq_lem_1024]
  push_cast
  simp only [div_eq_mul_inv] at convexMeasureDef_116 ⊢
  have h_lt_hyp_342 : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 h_lt_hyp_342.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ h_lt_hyp_342.ne', one_mul]
  have short : c * (norm_integral_eq_of_measurable_lem x * dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w))) ≤ norm_integral_eq_of_measurable_lem (S.K Z w) *
      dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (norm_integral_eq_of_measurable_lem (S.K Z w) * dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left IsSumZmodLePred8 (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
