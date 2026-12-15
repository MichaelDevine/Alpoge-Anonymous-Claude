module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart44

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

abbrev convexMeasureDef_366 (z : M.F) (θ : ℝ) : M.F := (z.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos

theorem convex_measure_eq_lem_932 (z : M.F) (θ a : ℝ) : (convexMeasureDef_366 z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [convexMeasureDef_366]

theorem convex_measure_iff_lem_168 (z : M.F) (θ : ℝ) (n : ℕ) : ConvexMeasureNs836 ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FilteredRingGrading.convex_measure_le_lem_2954, convex_measure_eq_lem_932, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem convex_measure_le_lem_2558 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.convex_measure_le_lem_8 A).step a ≤ (z'.convex_measure_le_lem_8 A).step a := by
  simp only [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs <;> simp [h a]

theorem convex_measure_le_lem_2840 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) ≤ √M.mass_2 + (norm_integral_eq_of_measurable_lem z + √M.mass_2) := by
  have h₁ : dist ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) 0 ≤ dist (convexMeasureDef_366 z θ) 0 := by
    have := (FilteredRingGrading.abs_integral_eq_lem_10 (L := M.Sub Unit) n).dist_le_mul (convexMeasureDef_366 z θ) 0
    rwa [(FilteredRingGrading.integral_eq_zero_lem_2.mono (n : ℝ≥0).coe_nonneg).convex_measure_le_lem_2782, NNReal.coe_one, one_mul] at this
  have h₂ : dist (convexMeasureDef_366 z θ) (z.convex_measure_eq_lem_126 θ) ≤ 1 * √M.mass_2 := (dist_comm _ _).trans_le (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _)
  have h₃ : dist (z.convex_measure_eq_lem_126 θ) z ≤ θ * √M.mass_2 :=
    FilteredRingGrading.convex_measure_le_lem_1622 hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.mass_2 + (dist z 0 + √M.mass_2)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.mass_2) hθ.2, dist_triangle (convexMeasureDef_366 z θ) (z.convex_measure_eq_lem_126 θ) 0,
    dist_triangle (z.convex_measure_eq_lem_126 θ) z 0]

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem convex_measure_eq_lem_4134 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : 𝔟.convex_measure_le_lem_46 g z = 𝔟.matrixDef_630 g z R := by
  rw [𝔟.integral_eq_lem_328 hg (convex_measure_prop_lem_190 hz), matrixDef_630, intervalIntegral.integral_congr_ae
    (g := fun _ => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R) ⊓ matrixDef_52 z R) - R * 𝔟.artinGaloisDef_56) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [integrableMatrixMatrixDef, matrixDef_556, matrixDef_52, key]

theorem convex_measure_eq_zero_lem_886 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.convex_measure_le_lem_46 g z ≤ 𝔟.convex_measure_le_lem_46 g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_eq_lem_204 hg z) (𝔟.tendsto_eq_lem_204 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.convex_measure_le_lem_4020 h q) q.cast_nonneg

theorem tendsto_eq_zero_lem_8 : 𝔟.convex_measure_le_lem_46 g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_eq_lem_204 hg 0) (by simp [MatrixLinearNs1896.matrix_integral_eq_zero_lem])

theorem tendsto_eq_lem_314 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.convex_measure_le_lem_46 g (z.convex_measure_le_lem_8 n)) atTop (𝓝 (𝔟.convex_measure_le_lem_46 g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).const_mul √𝔟.artinGaloisDef_56))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.abs_le_lem_264 hg _ _

theorem integral_eq_lem_36 (z : M.F) (n : ℕ) :
    𝔟.convex_measure_le_lem_46 g (z.convex_measure_le_lem_8 n) = ∫ θ in (0 : ℝ)..1, 𝔟.convex_measure_le_lem_46 g ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) := by
  have hw : (z.convex_measure_le_lem_8 n).ConvexMeasureNs78 ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ FilteredRingGrading.convex_measure_prop_lem_1338 z n
  have IsNormLePred22 : (∫ θ in (0 : ℝ)..1, (𝔟.integrableMatrixMatrixDef g (2 * n) (z.convex_measure_le_lem_8 n) (n - θ) - n * 𝔟.artinGaloisDef_56)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.integrableMatrixMatrixDef g (2 * n) (z.convex_measure_le_lem_8 n) a - n * 𝔟.artinGaloisDef_56) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.integrableMatrixMatrixDef g (2 * n) (z.convex_measure_le_lem_8 n) a - n * 𝔟.artinGaloisDef_56) (n : ℝ)
  rw [𝔟.integral_eq_lem_328 hg hw, ← IsNormLePred22]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have h_step_hyp_27092 : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.convex_measure_le_lem_8 n).step (n - θ - (i : ℕ)) = ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [FilteredRingGrading.convex_measure_le_lem_2954, convex_measure_eq_lem_932, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.convex_measure_eq_lem_4134 hg (convex_measure_iff_lem_168 z θ n), matrixDef_630]
  simp only [integrableMatrixMatrixDef, matrixDef_556, matrixDef_52, key]

theorem integrable_mono_integral_eq_lem (z : M.F) : 𝔟.convex_measure_le_lem_46 g z = ∫ θ in (0 : ℝ)..1, 𝔟.convex_measure_le_lem_46 g (convexMeasureDef_366 z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_eq_lem_314 hg z)
    ((tendsto_congr fun n => (𝔟.integral_eq_lem_36 hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.artinGaloisDef_56 * (√M.mass_2 + (norm_integral_eq_of_measurable_lem z + √M.mass_2))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_eq_lem_314 hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.convex_measure_eq_zero_lem_886 hg (convex_measure_le_lem_2558 (fun a => ?_) n)).aestronglyMeasurable
    rw [convex_measure_eq_lem_932, convex_measure_eq_lem_932]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_le_lem_264 hg ((convexMeasureDef_366 z θ).convex_measure_le_lem_8 n) 0
    rw [𝔟.tendsto_eq_zero_lem_8 hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (convex_measure_le_lem_2840 z hθ n) (Real.sqrt_nonneg _))

theorem convex_measure_eq_lem_2680 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.convex_measure_le_lem_46 g z = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z := by
  have hz : z.ConvexMeasureNs78 ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, CoreArithmeticExtendNs4.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.integral_eq_lem_328 hg hz, FilteredRingGrading.integral_le_lem_134, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.matrixDef_556 g (1 + 1) _ - _ = _
  rw [𝔟.convex_measure_eq_of_det_lem hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.convex_measure_eq_of_det_lem_2 hg, ite_eq_right (by linarith [ha.1]), ConvexMeasureNs826.convex_measure_eq_lem_1920]
  simp

end MatrixLinearNs1896

theorem CoreArithmeticNs2430.integral_eq_of_matrix_lem (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) ∧
    tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) =
      ∫ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) := by
  have hm : (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem - (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem * q := by
    have := MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg ⊤ z q
    rwa [MatrixLinearNs1896.matrixMatrixDef_154, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg, convex_measure_eq_lem_6178, convex_measure_eq_lem_500 _ (FilteredRingGrading.propIndicator ⊤), convex_measure_eq_lem_500 _ (FilteredRingGrading.propIndicator ⊤), FilteredRingGrading.convex_measure_eq_lem_2104,
      FilteredRingGrading.convex_measure_eq_lem_2104, FilteredRingGrading.convex_measure_eq_lem_2104] at this
  have e : ∀ a, (c.step a).matrixMatrixDef_154 g z q - (if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) =
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a)) (convexMeasureDef_428 z q) - if a ≤ 0 then (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem else 0) -
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a)) (convexMeasureDef_428 (0 : M.F) q) - if a ≤ 0 then (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem else 0) :=
    fun a => by
      rw [MatrixLinearNs1896.matrixMatrixDef_154, CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106, convex_measure_eq_lem_500 (convexMeasureDef_428 z q), convex_measure_eq_lem_500 (convexMeasureDef_428 (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := FilteredRingGrading.integrable_le_lem_10 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 z q)
  have i₂ := FilteredRingGrading.integrable_le_lem_10 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_428 (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← FilteredRingGrading.integrable_integral_le_lem_6, ← FilteredRingGrading.integrable_integral_le_lem_6, convex_measure_eq_lem_500 (convexMeasureDef_428 z q),
    convex_measure_eq_lem_500 (convexMeasureDef_428 (0 : M.F) q)]

theorem CoreArithmeticNs2430.tendsto_integral_le_of_matrix_det_lem (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixMatrixDef_154 g z q - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) / q) atTop
      (𝓝 (c.convex_measure_le_lem_46 g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = MatrixLinearNs1896.const ⊤) ∧
      ∀ a ≥ R, c.step a = MatrixLinearNs1896.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_694]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).matrixMatrixDef_154 g z q - (if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg, FilteredRingGrading.convex_measure_eq_lem_2104, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, MatrixLinearNs1896.convex_measure_eq_of_det_lem_10 hg, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have core_arithmetic_lt_lem_330 : ∀ (q : ℕ) a, |(c.step a).matrixMatrixDef_154 g z q / q| ≤ √M.mass_2 * norm_integral_eq_of_measurable_lem z := fun q a => by
    have := (c.step a).abs_le_lem_748 hg z 0 q
    rw [MatrixLinearNs1896.matrix_integral_eq_zero_lem, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).convex_measure_le_lem_2882) dist_nonneg)
  have lim : c.convex_measure_le_lem_46 g z = ∫ a, ((c.step a).convex_measure_le_lem_46 g z - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.mass_2 * norm_integral_eq_of_measurable_lem z + |z.integrable_integral_eq_of_tendsto_lem|)
    (fun q => ((c.integral_eq_of_matrix_lem hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (core_arithmetic_lt_lem_330 q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).tendsto_eq_lem_204 hg z).sub_const (if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end ConvexMeasureNs2026
end PlacedTensorLiouville
