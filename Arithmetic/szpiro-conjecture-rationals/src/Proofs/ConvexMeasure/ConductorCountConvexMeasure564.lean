module
public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 MeasureTheory Set

private noncomputable def convexMeasureDef_564 (X u : ℝ) : ℝ := 2 * (√(u + X / 27) - √u)

private lemma convex_measure_eq_lem_1228 {S : Set ℝ} {r : ℝ} (h₁ : Ioo (-r) r ⊆ S)
    (h₂ : S ⊆ Icc (-r) r) : volume S = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((measure_mono h₂).trans_eq ?_) ((le_of_eq ?_).trans (measure_mono h₁))
  · rw [Real.volume_Icc]; congr 1; ring
  · rw [Real.volume_Ioo]; congr 1; ring

private lemma abs_le_lem_1138 (v : ℝ) : volume {b : ℝ | b ^ 2 ≤ v} = ENNReal.ofReal (2 * √v) :=
  convex_measure_eq_lem_1228 (fun _ hb => (Real.sq_lt.mpr hb).le)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt hb))

private lemma abs_le_lem_592 (v : ℝ) : volume {b : ℝ | b ^ 2 < v} = ENNReal.ofReal (2 * √v) :=
  convex_measure_eq_lem_1228 (fun _ hb => Real.sq_lt.mpr hb)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt (le_of_lt hb)))

private lemma abs_le_lem_642 (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_closed_hyp_32 : {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = {b | b ^ 2 ≤ u + c} \ {b | b ^ 2 ≤ u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_le.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨lt_of_not_ge h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 ≤ u} ⊆ {b | b ^ 2 ≤ u + c} := fun b (hb : b ^ 2 ≤ u) =>
    show b ^ 2 ≤ u + c by linarith
  rw [h_closed_hyp_32, measure_sdiff hsub
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [abs_le_lem_1138]; exact ENNReal.ofReal_ne_top), abs_le_lem_1138, abs_le_lem_1138, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma abs_le_lem_582 (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_closed_hyp_32 : {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = {b | b ^ 2 < u + c} \ {b | b ^ 2 < u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_lt.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨le_of_not_gt h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 < u} ⊆ {b | b ^ 2 < u + c} := fun b (hb : b ^ 2 < u) =>
    show b ^ 2 < u + c by linarith
  rw [h_closed_hyp_32, measure_sdiff hsub
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [abs_le_lem_592]; exact ENNReal.ofReal_ne_top), abs_le_lem_592, abs_le_lem_592, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma convex_measure_le_lem_432 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ convexMeasureDef_564 X u := by
  have := Real.sqrt_le_sqrt (show u ≤ u + X / 27 by linarith)
  unfold convexMeasureDef_564
  linarith

private lemma convex_measure_le_lem_4162 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) :
    convexMeasureDef_564 X u ≤ 2 * √(X / 27) := by
  unfold convexMeasureDef_564
  rcases le_total u 0 with hu | hu
  · have := Real.sqrt_le_sqrt (show u + X / 27 ≤ X / 27 by linarith)
    rw [Real.sqrt_eq_zero'.mpr hu]
    linarith
  · have h₁ := Real.sq_sqrt hu
    have h₂ := Real.sq_sqrt (show 0 ≤ X / 27 by positivity)
    have h₃ := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg (X / 27))
    have h₄ : √(u + X / 27) ≤ √((√u + √(X / 27)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h₄
    linarith

private lemma sqrt_mono_le_lem (X : ℝ) : MonotoneOn (convexMeasureDef_564 X) (Iic 0) := by
  intro u (hu : u ≤ 0) v (core_arithmetic_eq_lem_15176 : v ≤ 0) huv
  simp only [convexMeasureDef_564, Real.sqrt_eq_zero'.mpr hu, Real.sqrt_eq_zero'.mpr core_arithmetic_eq_lem_15176]
  gcongr

private lemma convex_measure_prop_lem_390 {X : ℝ} (hX : 0 ≤ X) :
    AntitoneOn (convexMeasureDef_564 X) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (core_arithmetic_eq_lem_15176 : 0 ≤ v) huv
  have hc : 0 ≤ X / 27 := by positivity
  have key : √(v + X / 27) * √u ≤ √(u + X / 27) * √v := by
    rw [← Real.sqrt_mul (show 0 ≤ v + X / 27 by linarith) u,
      ← Real.sqrt_mul (show 0 ≤ u + X / 27 by linarith) v]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left huv hc])
  have hsq : (√(v + X / 27) + √u) ^ 2 ≤ (√(u + X / 27) + √v) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ v + X / 27 by linarith), Real.sq_sqrt hu,
      Real.sq_sqrt (show 0 ≤ u + X / 27 by linarith), Real.sq_sqrt core_arithmetic_eq_lem_15176]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  unfold convexMeasureDef_564
  linarith

private lemma convex_measure_le_lem_2134 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ absDef_206 σ X = fun a => convexMeasureDef_564 X ((s - 4 * a ^ 3) / 27) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ IsAbsLePred182 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [IsAbsLePred182, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [absDef_206, this, abs_le_lem_642 _ _ (by positivity), ← convexMeasureDef_564,
      ENNReal.toReal_ofReal (convex_measure_le_lem_432 hX _)]
  · refine ⟨-X, by linarith, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ IsAbsLePred182 (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [IsAbsLePred182, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [absDef_206, this, abs_le_lem_582 _ _ (by positivity), ← convexMeasureDef_564,
      ENNReal.toReal_ofReal (convex_measure_le_lem_432 hX _)]

private lemma mono_eq_lem_4 {X s : ℝ} (hX : 0 ≤ X) (hs : s ≤ 0) :
    ∃ c : ℝ, MonotoneOn (fun a => convexMeasureDef_564 X ((s - 4 * a ^ 3) / 27)) (Iic c) ∧
      AntitoneOn (fun a => convexMeasureDef_564 X ((s - 4 * a ^ 3) / 27)) (Ici c) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 4 * c ^ 3 = s := ⟨-(-s / 4) ^ (((3 : ℕ) : ℝ)⁻¹), by
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring⟩
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  refine ⟨c, fun a (ha : a ≤ c) b (hb : b ≤ c) hab => ?_, fun a (ha : c ≤ a) b _ hab => ?_⟩
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr hb
    exact convex_measure_prop_lem_390 hX (show (0 : ℝ) ≤ (s - 4 * b ^ 3) / 27 by linarith)
      (show (0 : ℝ) ≤ (s - 4 * a ^ 3) / 27 by linarith) (by linarith)
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr ha
    exact sqrt_mono_le_lem X (show (s - 4 * b ^ 3) / 27 ≤ 0 by linarith)
      (show (s - 4 * a ^ 3) / 27 ≤ 0 by linarith) (by linarith)

theorem convex_measure_eq_lem_4622 : IsMonoExistsPred4 := by
  intro σ hσ V hV
  obtain ⟨s, hs, artin_galois_le_lem_3434⟩ := convex_measure_le_lem_2134 hσ hV
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : 2 * √(V / 27) ≤ V ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ V / 27 by positivity), Real.sq_sqrt hV,
      Real.sqrt_nonneg (V / 27), Real.sqrt_nonneg V]
  rw [artin_galois_le_lem_3434]
  exact ⟨fun a => ⟨convex_measure_le_lem_432 hV _, (convex_measure_le_lem_4162 hV _).trans witt_subspace_prop_of_mvpoly_poly_lem_138⟩,
    mono_eq_lem_4 hV hs⟩

end Corollaries.ConductorCount
