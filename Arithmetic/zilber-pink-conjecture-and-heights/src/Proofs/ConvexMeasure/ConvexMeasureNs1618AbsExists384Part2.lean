module
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1618CoreArithmeticNs706Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1618

open ConvexMeasureNs1562

variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → convexMeasureDef_416} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem abs_exists_lem_384 (IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z) (hF : ConvexMeasureNs1988 R F) (w : σ × Fin R.n → ℝ≥0) : norm_integral_eq_of_measurable_lem (W.K F w) = norm_integral_eq_of_measurable_lem (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 hF,
    W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 IsConvexMeasureExistsPred82]

omit [DecidableEq σ] in
theorem sum_le_lem_1412 (hn : 0 < R.n) (hF : ∀ δ, R.ConvexMeasureNs40 (F δ) (f δ)) (hi : R.ConvexMeasureNs588 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.matrix_linear_le_lem_4 (f δ)) (hu : R.CoreArithmeticNs1252 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * mass_2 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 * dist x (W.K F w) ≤ W.D x := by
  have sumDef_588 : ConvexMeasureNs1988 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * mass_2 R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 * dist x (W.K F w)) ≤ t δ * tensorLiouvilleDef_126 x (W.toConvexMeasureNs1562.ζ 1 (F δ)) := by
    intro δ
    have hm := W.toConvexMeasureNs1562.convex_measure_eq_lem_5674 sumDef_588 w δ
    have hl := ConvexMeasureNs1358.convex_measure_le_lem_3238 (W.toConvexMeasureNs1562.ζ 1 (F δ)) (W.K F w) x
    rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_6328 (hF δ) 1, NNReal.coe_one, one_mul, ConvexMeasureNs1358.convex_measure_eq_lem_500 _ (W.K F w), hm,
      ConvexMeasureNs1358.convex_measure_eq_lem_500, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 * dist x (W.K F w) =
      ∑ δ, t δ * (√W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38 * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.sum_le_lem_382 hn hF ht hu x]

theorem sumDef_16 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w = s) (hn : norm_integral_eq_of_measurable_lem s = norm_integral_eq_of_measurable_lem (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (mass_2 R.n W.κ (fun j => w (α, j)) - mass_2 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := norm_integral_eq_of_measurable_lem (W.K Z w) with hN
  have val_fld_4070 : 0 ≤ N := dist_nonneg
  have h_norm_lt_hyp_24 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.prop_fld_1890 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.convexMeasureDef_398 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, core_arithmetic_exists_lem_630⟩ := W.convex_measure_le_of_log_lem_6 Z z α γ w 𝔭 coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.core_arithmetic_le_lem_1526 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.core_arithmetic_eq_zero_lem_512 𝔭 x h, W.core_arithmetic_eq_zero_lem_512 𝔭 s h, h_norm_lt_hyp_24] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx val_fld_4070) hd.le
    have matrix_linear_eq_lem_12938 : 𝔭.depth R * (W.convexMeasureDef_398 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.convexMeasureDef_398 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.convexMeasureDef_398 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.prop_fld_1284 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [h_norm_lt_hyp_24, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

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
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α submoduleZmodSubmoduleDef with hf
  set t := Function.update (Function.update (fun δ => R.matrix_linear_le_lem_4 (z δ)) γ (R.matrix_linear_le_lem_4 (z γ) - d)) α (R.matrix_linear_le_lem_4 (z γ) + d)
    with htd
  have hFs : ∀ δ, R.ConvexMeasureNs40 (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.matrix_linear_le_lem_4 (f δ) := by
    intro δ
    have h0 := (IsConvexMeasureExistsPred82.2.1 γ).tendsto_eventually_lem_36.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, h_mem_hyp_3538]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(IsConvexMeasureExistsPred82.2.1 δ).tendsto_eventually_lem_36.1, le_rfl⟩
  have sumDef_588 : ConvexMeasureNs1988 R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine sumDef_16 W h hd IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem hz hw ⟨submoduleZmodSubmoduleDef, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact abs_exists_lem_384 W (ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82) sumDef_588 w
  · have h_step_hyp_47996 := sum_le_lem_1412 W hn hFs hi ht hu w x
    have hsum := sum_eq_lem_2088 coeff_ne_zero_of_val_lem (fun δ => R.matrix_linear_le_lem_4 (z δ))
      (fun δ => mass_2 R.n W.κ (fun j => w (δ, j))) d log_height_finrank_log_le_lem_8
    rw [← htd] at hsum
    have h_le_hyp_6564 := W.sum_eq_lem_1504 hn IsConvexMeasureExistsPred82 w
    rw [hK]
    linarith

end PlacedTensorLiouville.Heights.ConvexMeasureNs1618
