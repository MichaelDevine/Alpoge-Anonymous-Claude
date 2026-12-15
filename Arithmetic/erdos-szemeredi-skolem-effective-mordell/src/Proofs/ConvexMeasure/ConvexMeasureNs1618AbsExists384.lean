module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart6
public import Proofs.ConvexMeasure.ConvexMeasureNs1618CoreArithmeticNs706

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1618

open ConvexMeasureNs1562

variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → convexMeasureDef_416} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem abs_exists_lem_384 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (hF : ConvexMeasureNs1988 R F) (w : σ × Fin R.n → ℝ≥0) : norm_integral_eq_of_measurable_lem (W.K F w) = norm_integral_eq_of_measurable_lem (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 IsConvexMeasureExistsPred82, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 hF]

omit [DecidableEq σ] in
theorem sum_le_lem_1412 (hn : 0 < R.n) (hF : ∀ δ, R.ConvexMeasureNs40 (F δ) (f δ)) (hi : R.ConvexMeasureNs588 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.matrix_linear_le_lem_4 (f δ)) (hu : R.CoreArithmeticNs1252 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * mass_2 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 * dist x (W.K F w) ≤ W.D x := by
  have lin_indep_exists_lem : ConvexMeasureNs1988 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.sum_le_lem_382 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have IsSumZmodLePred8 := ConvexMeasureNs1358.convex_measure_le_lem_3238 (W.toConvexMeasureNs1562.ζ 1 (F δ)) (W.K F w) x
  rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_6328 (hF δ), NNReal.coe_one, one_mul, ConvexMeasureNs1358.convex_measure_eq_lem_500, W.toConvexMeasureNs1562.convex_measure_eq_lem_5674 lin_indep_exists_lem,
    ConvexMeasureNs1358.convex_measure_eq_lem_500, dist_comm] at IsSumZmodLePred8
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem sumDef_16 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w = s) (hn : norm_integral_eq_of_measurable_lem s = norm_integral_eq_of_measurable_lem (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (mass_2 R.n W.κ (fun j => w (α, j)) - mass_2 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toConvexMeasureNs1562.convex_measure_eq_lem_1870 h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := norm_integral_eq_of_measurable_lem (W.K Z w) with hN
  have val_fld_4070 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, sum_ne_zero_of_abs_lem, wittSubspaceDef_534⟩ := W.convex_measure_le_of_log_lem_6 Z z α γ w 𝔭 coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have val_fld_128 : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at sum_ne_zero_of_abs_lem
  have IsSumZmodLePred8 := W.toConvexMeasureNs1562.convex_measure_le_lem_2522 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.prop_fld_1890 𝔭 _ h, ← hN] at IsSumZmodLePred8
  have h_eq_hyp_6858 := mul_le_mul_of_nonneg_left (IsSumZmodLePred8.trans (mul_le_mul_of_nonneg_right sum_ne_zero_of_abs_lem val_fld_4070)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem hC]

theorem convex_measure_prop_of_log_lem_30 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (coeff_ne_zero_of_val_lem : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (log_height_finrank_log_le_lem_8 : R.matrix_linear_le_lem_4 (z α) = R.matrix_linear_le_lem_4 (z γ)) (hdt : 𝔭.depth R ≤ R.matrix_linear_le_lem_4 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) {submoduleZmodSubmoduleDef : ℕ → ℝ} (hL : R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef)
    (h_mem_hyp_3538 : R.matrix_linear_le_lem_4 submoduleZmodSubmoduleDef = R.matrix_linear_le_lem_4 (z γ) + 𝔭.depth R) {Y : convexMeasureDef_416} {y : ℕ → ℝ} (hY : R.ConvexMeasureNs40 Y y) (hy : R.matrix_linear_le_lem_4 y = R.matrix_linear_le_lem_4 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) (hi : R.ConvexMeasureNs588 F)
    (hu : R.CoreArithmeticNs1252 F (Function.update (Function.update (fun δ => R.matrix_linear_le_lem_4 (z δ)) γ (R.matrix_linear_le_lem_4 (z γ) - 𝔭.depth R)) α
      (R.matrix_linear_le_lem_4 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.matrix_linear_le_lem_4 (z δ)) γ (R.matrix_linear_le_lem_4 (z γ) - 𝔭.depth R)) α
    (R.matrix_linear_le_lem_4 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α submoduleZmodSubmoduleDef
  have data : ∀ δ, R.ConvexMeasureNs40 (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.matrix_linear_le_lem_4 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, h_mem_hyp_3538.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne coeff_ne_zero_of_val_lem.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ, (IsConvexMeasureExistsPred82.2.1 δ).tendsto_eventually_lem_36.1, le_rfl⟩
  have lin_indep_exists_lem : ConvexMeasureNs1988 R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine sumDef_16 W h hd IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz hw ⟨_, hL⟩ hK (abs_exists_lem_384 W (ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82) lin_indep_exists_lem w) hC fun x => ?_
  have low := sum_le_lem_1412 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_eq_lem_2088 coeff_ne_zero_of_val_lem (fun δ => R.matrix_linear_le_lem_4 (z δ)) _ _ log_height_finrank_log_le_lem_8, ← W.sum_eq_lem_1504 hn IsConvexMeasureExistsPred82, ← ht] at low

end PlacedTensorLiouville.Heights.ConvexMeasureNs1618
