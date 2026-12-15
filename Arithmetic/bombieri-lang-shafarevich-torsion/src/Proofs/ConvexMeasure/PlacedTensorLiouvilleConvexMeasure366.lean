module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart24

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

abbrev convexMeasureDef_366 (z : M.F) (θ : ℝ) : M.F := (z.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos

theorem convex_measure_eq_lem_932 (z : M.F) (θ a : ℝ) : (convexMeasureDef_366 z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem convex_measure_iff_lem_168 (z : M.F) (θ : ℝ) (n : ℕ) : ConvexMeasureNs836 ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) n := by
  refine ⟨fun a => ?_, (FilteredRingGrading.convex_measure_prop_lem_1338 _ n).low _ le_rfl, (FilteredRingGrading.convex_measure_prop_lem_1338 _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [FilteredRingGrading.convex_measure_le_lem_2954, convex_measure_eq_lem_932, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem convex_measure_le_lem_2558 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.convex_measure_le_lem_8 A).step a ≤ (z'.convex_measure_le_lem_8 A).step a := by
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem convex_measure_le_lem_2840 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) ≤ √M.mass_2 + (norm_integral_eq_of_measurable_lem z + √M.mass_2) := by
  have clip := (FilteredRingGrading.abs_integral_eq_lem_10 (n : ℝ≥0)).dist_le_mul (convexMeasureDef_366 z θ) 0
  rw [(FilteredRingGrading.integral_eq_zero_lem_2.mono (NNReal.coe_nonneg _)).convex_measure_le_lem_2782, NNReal.coe_one, one_mul] at clip
  have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (z.convex_measure_eq_lem_126 θ)
  rw [one_mul, dist_comm] at round
  have const : norm_integral_eq_of_measurable_lem ((0 : M.F).convex_measure_eq_lem_126 θ) ≤ √M.mass_2 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [FilteredRingGrading.convex_measure_eq_lem_6068]
    have := FilteredRingGrading.convex_measure_le_lem_3332 (x := (FilteredRingGrading.const θ : M.F)) (R := 1)
      (FilteredRingGrading.convex_measure_lt_lem_302 (by linarith [hθ.1])) fun a ha => FilteredRingGrading.convex_measure_le_lem_886 (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.convex_measure_eq_lem_126 θ) ((0 : M.F).convex_measure_eq_lem_126 θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (FilteredRingGrading.convex_measure_eq_lem_4590 z 0 θ).le const))))

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem convex_measure_eq_lem_4134 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : 𝔟.convex_measure_le_lem_46 g z = 𝔟.matrixDef_630 g z R := by
  rw [𝔟.integral_eq_lem_328 hg (convex_measure_prop_lem_190 hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.matrixDef_630 g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [integrableMatrixMatrixDef, step]
  rfl

theorem convex_measure_eq_zero_lem_886 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.convex_measure_le_lem_46 g z ≤ 𝔟.convex_measure_le_lem_46 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_eq_lem_204 hg z) (𝔟.tendsto_eq_lem_204 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.convex_measure_le_lem_4020 h q) q.cast_nonneg

theorem tendsto_eq_zero_lem_8 : 𝔟.convex_measure_le_lem_46 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_eq_lem_204 hg 0) (by simp [matrix_integral_eq_zero_lem])

theorem tendsto_eq_lem_314 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.convex_measure_le_lem_46 g (z.convex_measure_le_lem_8 n)) atTop (𝓝 (𝔟.convex_measure_le_lem_46 g z)) := by
  have lim := (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).const_mul √𝔟.artinGaloisDef_56
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.abs_le_lem_264 hg _ _

theorem integral_eq_lem_36 (z : M.F) (n : ℕ) :
    𝔟.convex_measure_le_lem_46 g (z.convex_measure_le_lem_8 n) = ∫ θ in (0 : ℝ)..1, 𝔟.convex_measure_le_lem_46 g ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.integrableMatrixMatrixDef g (2 * n) (z.convex_measure_le_lem_8 n) a - n * 𝔟.artinGaloisDef_56) n
  rw [sub_zero] at flip
  rw [𝔟.integral_eq_lem_328 hg (R := n) (FilteredRingGrading.convex_measure_prop_lem_1338 z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.convex_measure_eq_lem_4134 hg (convex_measure_iff_lem_168 z θ n), matrixDef_630, integrableMatrixMatrixDef, matrixDef_556, matrixDef_52]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [FilteredRingGrading.convex_measure_le_lem_2954, convex_measure_eq_lem_932, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem integrable_mono_integral_eq_lem (z : M.F) : 𝔟.convex_measure_le_lem_46 g z = ∫ θ in (0 : ℝ)..1, 𝔟.convex_measure_le_lem_46 g (convexMeasureDef_366 z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_eq_lem_314 hg z) ?_
  simp only [𝔟.integral_eq_lem_36 hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.artinGaloisDef_56 * (√M.mass_2 + (norm_integral_eq_of_measurable_lem z + √M.mass_2))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_eq_lem_314 hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.convex_measure_eq_zero_lem_886 hg (convex_measure_le_lem_2558 (fun a => ?_) _)).aestronglyMeasurable
    rw [convex_measure_eq_lem_932, convex_measure_eq_lem_932]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_le_lem_264 hg ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) 0
    rw [𝔟.tendsto_eq_zero_lem_8 hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (convex_measure_le_lem_2840 z hθ n) (Real.sqrt_nonneg _))

theorem convex_measure_eq_lem_2680 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.convex_measure_le_lem_46 g z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z := by
  have hz : z.ConvexMeasureNs78 (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.integral_eq_lem_328 hg hz, FilteredRingGrading.integral_le_lem_134, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [integrableMatrixMatrixDef, 𝔟.convex_measure_eq_of_det_lem hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.convex_measure_eq_of_det_lem_2 hg,
      ite_eq_right ha.1.not_ge]
    simp [ConvexMeasureNs826.convex_measure_eq_lem_1920]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CoreArithmeticExtendNs4.val_bot, sub_zero]

end MatrixLinearNs1896

theorem CoreArithmeticNs2430.integral_eq_of_matrix_lem (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) ∧
    tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) =
      ∫ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) := by
  have mean : (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem - (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem * q := by
    have := MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg ⊤ z q
    rw [MatrixLinearNs1896.matrixMatrixDef_154, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg, convex_measure_eq_lem_6178, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 0 q)] at this
    simpa only [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] using this
  have e : ∀ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) =
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a)) (convexMeasureDef_428 z q) - if a ≤ 0 then (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem else 0) -
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a)) (convexMeasureDef_428 0 q) - if a ≤ 0 then (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem else 0) := by
    intro a
    rw [MatrixLinearNs1896.matrixMatrixDef_154, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 0 q), ← mean]
    change _ = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q)) _ - _ - (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(FilteredRingGrading.integrable_le_lem_10 _ _).sub (FilteredRingGrading.integrable_le_lem_10 _ _), ?_⟩
  rw [integral_sub (FilteredRingGrading.integrable_le_lem_10 _ _) (FilteredRingGrading.integrable_le_lem_10 _ _), ← FilteredRingGrading.integrable_integral_le_lem_6, ← FilteredRingGrading.integrable_integral_le_lem_6,
    convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 0 q)]

theorem CoreArithmeticNs2430.tendsto_integral_le_of_matrix_det_lem (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) / q) atTop
      (𝓝 (c.convex_measure_le_lem_46 g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.convex_measure_le_lem_46 g z = ∫ a, ((c.step a).convex_measure_le_lem_46 g z - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) / q =
      (c.step a).matrixMatrixDef_154 g z q / q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass_2 * norm_integral_eq_of_measurable_lem z + |z.integrable_integral_eq_of_tendsto_lem|)
    (.of_forall fun q => ((c.integral_eq_of_matrix_lem hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have IsSumZmodLePred8 := (c.step a).abs_le_lem_748 hg z 0 q
      rw [MatrixLinearNs1896.matrix_integral_eq_zero_lem, zero_div, sub_zero] at IsSumZmodLePred8
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (IsSumZmodLePred8.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).convex_measure_le_lem_2882) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = MatrixLinearNs1896.const ⊤ :=
        le_antisymm (fun e => le_top.trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg, ite_eq_left h.2.le, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = MatrixLinearNs1896.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (MatrixLinearNs1896.convex_measure_eq_lem_694 e).le.trans bot_le
      rw [bot, MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg, ite_eq_right (by linarith [h.2]), FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, zero_mul, sub_self]
  · refine (((c.step a).tendsto_eq_lem_204 hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end ConvexMeasureNs2026
end PlacedTensorLiouville
