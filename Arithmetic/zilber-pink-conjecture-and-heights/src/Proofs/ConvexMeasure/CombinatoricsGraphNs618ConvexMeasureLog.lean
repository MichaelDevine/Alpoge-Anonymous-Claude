module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralEq52
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart46

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_of_log_prime_lem_4 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} (c : Core W) (D : ConvexMeasureNs90 c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂zmodDef_38 p ≤ 4 * l ^ 2)
    (h_step_hyp_47216 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂))
    (z : Fin k → W.M.F) (E' : ConvexMeasureNs2026.Data2 W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (witt_subspace_prop_lem_538 : ∀ v : Fin k, dist (z v) (c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).convex_measure_eq_lem_120 ((Q : AlgClosureLoc6 p), 1)) ≤ 1)
    (core_arithmetic_eq_lem_15176 : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : AlgClosureLoc6 p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, tensorLiouvilleDef_126 (z v) (h (-((v : ℕ) : ℤ))) - norm_integral_eq_of_measurable_lem (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : ConvexMeasureNs1140 p (convex_measure_eq_lem_5644 k f) := ConvexMeasureNs1870.convex_measure_eq_lem_2158 k hf
  have hr : ConvexMeasureNs1140 p (f - convex_measure_eq_lem_5644 k f) := ConvexMeasureNs1870.convex_measure_lt_lem_112 k hf
  have hm : D.m = zmodDef_38 p := D.convex_measure_eq_lem_2316 hp3
  have h_step_hyp_45128 : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have h_step_hyp_47996 : ∀ s : ℤ, dist ((E'.h W.mass).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p), 1))
      ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := sum_le_lem_1186 c hkp E' hg s fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => witt_subspace_prop_lem_538 v
        _ = k * δ := by simp
    have h_mem_hyp_480 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have h_mem_hyp_2180 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra coeff_ne_zero_of_val_lem
      linarith [(hsupp μ coeff_ne_zero_of_val_lem).2]
    have h2 := zmod_eq_lem_708 D hk hkp hf h_mem_hyp_480 (show (0 : ℝ) ≤ 2 * l by linarith) h_mem_hyp_2180 he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k)
          (fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤ 1 := by
      rw [← c.convex_measure_eq_zero_lem_566, c.convex_measure_eq_lem_1636.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p), 1)) (c.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k)
          (fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂))]
  have h_eq_hyp_3334 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with h_le_hyp_532 | hs
    · rw [h_le_hyp_532]
      linarith [dist_triangle (h Q) ((E'.h W.mass).convex_measure_eq_lem_120 ((Q : AlgClosureLoc6 p), 1))
        ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)), h_step_hyp_47996 Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [core_arithmetic_eq_lem_15176 v, h_step_hyp_47996 (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : AlgClosureLoc6 p), 1))
        ((k : ℝ≥0) • c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂))]
  refine ⟨h_eq_hyp_3334, ?_⟩
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← h_step_hyp_60652] at h_eq_hyp_3334
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (zmodDef_38 p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have core_arithmetic_le_lem_4728 := hint _ hf'.1 (ConvexMeasureNs1870.convex_measure_eq_zero_lem_1002 k f)
  have core_arithmetic_le_lem_2850 := hint _ hr.1 fun μ => (tsub_le_self : f μ - convex_measure_eq_lem_5644 k f μ ≤ f μ)
  have hsq : ∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2 ∂zmodDef_38 p + ∫ μ, ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2 ∂zmodDef_38 p ≤ 4 * l ^ 2 := by
    rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
    refine le_trans (integral_mono (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have matrix_linear_eq_zero_lem_1192 := ConvexMeasureNs1870.convex_measure_eq_zero_lem_1002 k f μ
    have h0 : (0 : ℝ) ≤ convex_measure_eq_lem_5644 k f μ := (convex_measure_eq_lem_5644 k f μ).2
    have h1 : (convex_measure_eq_lem_5644 k f μ : ℝ) ≤ f μ := by exact_mod_cast matrix_linear_eq_zero_lem_1192
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub matrix_linear_eq_zero_lem_1192]
    nlinarith
  have h_step_hyp_6768 : ∀ s : ℤ, norm_integral_eq_of_measurable_lem (T s) ^ 2 =
      ∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2 ∂zmodDef_38 p + ∫ μ, ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2 ∂zmodDef_38 p := by
    intro s
    rw [h_step_hyp_60652, ConvexMeasureNs514.integral_eq_of_zmod_lem_6 D he (s : ZMod p) hf' hr, hm]
  have h_le_hyp_8126 : ∀ s : ℤ, norm_integral_eq_of_measurable_lem (T s) ≤ 2 * l := by
    intro s
    have := h_step_hyp_6768 s
    nlinarith [convex_measure_eq_zero_lem_728 (T s)]
  have h_le_hyp_11888 : ∀ v : Fin k, norm_integral_eq_of_measurable_lem (c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.convex_measure_eq_lem_6734 _ 0).2, h_step_hyp_45128 v]
    have key : norm_integral_eq_of_measurable_lem (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← convex_measure_eq_zero_lem_266, D.integral_eq_lem_164 hf hf (ConvexMeasureNs514.matrix_linear_prop_of_zmod_lem_22 he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).computable_eq_lem_10, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂zmodDef_38 p = ∫ μ, (f μ : ℝ) ^ 2 ∂zmodDef_38 p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [convex_measure_eq_zero_lem_728 (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have h_step_hyp_33210 : ∀ v : Fin k, tensorLiouvilleDef_126 (c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.convexMeasureDef_4 (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * convex_measure_eq_lem_5644 k f μ) ∂zmodDef_38 p := by
    intro v
    rw [convex_measure_eq_lem_5064, (c.convex_measure_eq_lem_6734 _ _).1, h_step_hyp_45128 v, h_step_hyp_60652, ConvexMeasureNs514.integral_eq_of_zmod_lem_8 D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have h_le_hyp_15186 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0) • c.convexMeasureDef_4 (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2 ∂zmodDef_38 p + ∫ μ, ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2 ∂zmodDef_38 p) := by
    rw [convex_measure_eq_lem_6884, (c.convex_measure_eq_lem_6734 _ 0).2, mul_pow, h_step_hyp_6768, NNReal.coe_natCast]
  have h_step_hyp_38292 : ∀ s : ℤ, norm_integral_eq_of_measurable_lem ((k : ℝ≥0) • c.convexMeasureDef_4 (T s)) ≤ k * (2 * l) := by
    intro s
    rw [convex_measure_eq_lem_6884, (c.convex_measure_eq_lem_6734 _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (h_le_hyp_8126 s) (by positivity)
  have gen : ∀ (submoduleDef_176 hh X Y : W.M.F) (I : ℝ), tensorLiouvilleDef_126 X Y = I → dist submoduleDef_176 X ≤ δ → dist hh Y ≤ k * δ + 2 →
      norm_integral_eq_of_measurable_lem X ≤ 2 * l → norm_integral_eq_of_measurable_lem Y ≤ k * (2 * l) →
      tensorLiouvilleDef_126 submoduleDef_176 hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro submoduleDef_176 hh X Y I hI h_eq_hyp_6500 h_le_hyp_10410 h_step_hyp_30182 h_log_le_hyp_506
    have e1 := convex_measure_le_lem_66 submoduleDef_176 hh Y
    have e2 := convex_measure_le_lem_66 Y submoduleDef_176 X
    rw [convex_measure_eq_lem_500 Y submoduleDef_176, convex_measure_eq_lem_500 Y X] at e2
    have hnz : norm_integral_eq_of_measurable_lem submoduleDef_176 ≤ 2 * l + δ := by
      have : norm_integral_eq_of_measurable_lem submoduleDef_176 ≤ norm_integral_eq_of_measurable_lem X + dist submoduleDef_176 X := by
        unfold norm_integral_eq_of_measurable_lem
        linarith [dist_triangle submoduleDef_176 X 0]
      linarith
    have p1 : norm_integral_eq_of_measurable_lem submoduleDef_176 * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz h_le_hyp_10410 dist_nonneg (by linarith)
    have p2 : norm_integral_eq_of_measurable_lem Y * dist submoduleDef_176 X ≤ k * (2 * l) * δ :=
      mul_le_mul h_log_le_hyp_506 h_eq_hyp_6500 dist_nonneg (by positivity)
    linarith
  have IsAbsExistsPred358 : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → norm_integral_eq_of_measurable_lem Y ≤ k * (2 * l) →
      norm_integral_eq_of_measurable_lem Y ^ 2 - norm_integral_eq_of_measurable_lem hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y h_le_hyp_10410 h_log_le_hyp_506
    have ha := convex_measure_eq_zero_lem_728 Y
    have hb := convex_measure_eq_zero_lem_728 hh
    have ht : norm_integral_eq_of_measurable_lem Y - norm_integral_eq_of_measurable_lem hh ≤ k * δ + 2 := by
      have : norm_integral_eq_of_measurable_lem Y ≤ norm_integral_eq_of_measurable_lem hh + dist Y hh := by
        unfold norm_integral_eq_of_measurable_lem
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left ht ha
    have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left h_log_le_hyp_506 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem Y - norm_integral_eq_of_measurable_lem hh)]
  have h_step_hyp_25066 : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h_sum_hyp_90 : ∑ v : Fin k, tensorLiouvilleDef_126 (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * convex_measure_eq_lem_5644 k f μ) ∂zmodDef_38 p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (h_step_hyp_33210 v) (witt_subspace_prop_lem_538 v) (h_eq_hyp_3334 _ (h_step_hyp_25066 v)) (h_le_hyp_11888 v) (h_step_hyp_38292 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum_hyp_90
  have h_nat_deg_hyp_20 := IsAbsExistsPred358 (h Q) _ (h_eq_hyp_3334 Q (Finset.mem_insert_self _ _)) (h_step_hyp_38292 Q)
  rw [h_le_hyp_15186] at h_nat_deg_hyp_20
  have h_step_hyp_9926 := integral_eq_lem_52 k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have witt_subspace_eq_lem_336 : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have core_arithmetic_exists_lem_182 : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have matrix_linear_ne_zero_lem_334 : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have core_arithmetic_exists_lem_1208 := mul_le_mul_of_nonneg_left matrix_linear_ne_zero_lem_334 (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end AnalyticZeroFree
