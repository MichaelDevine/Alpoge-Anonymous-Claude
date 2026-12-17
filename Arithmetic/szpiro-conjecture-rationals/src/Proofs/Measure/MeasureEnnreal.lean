module
public import Proofs.Measure.MeasurePrimeCoprime3

public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 MeasureTheory Set

private noncomputable def auxDef_8839 (X u : ℝ) : ℝ := 2 * (√(u + X / 27) - √u)

private lemma measure_ennreal_eq_lem {S : Set ℝ} {r : ℝ} (h₁ : Ioo (-r) r ⊆ S)
    (h₂ : S ⊆ Icc (-r) r) : volume S = ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((measure_mono h₂).trans_eq ?_) ((le_of_eq ?_).trans (measure_mono h₁))
  · rw [Real.volume_Icc]; congr 1; ring
  · rw [Real.volume_Ioo]; congr 1; ring

private lemma measure_ennreal_le_lem_4 (v : ℝ) : volume {b : ℝ | b ^ 2 ≤ v} = ENNReal.ofReal (2 * √v) :=
  measure_ennreal_eq_lem (fun _ hb => (Real.sq_lt.mpr hb).le)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt hb))

private lemma measure_ennreal_lt_lem (v : ℝ) : volume {b : ℝ | b ^ 2 < v} = ENNReal.ofReal (2 * √v) :=
  measure_ennreal_eq_lem (fun _ hb => Real.sq_lt.mpr hb)
    (fun _ hb => abs_le.mp (Real.abs_le_sqrt (le_of_lt hb)))

private lemma measure_ennreal_le_lem_2 (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_step_10179 : {b : ℝ | u < b ^ 2 ∧ b ^ 2 ≤ u + c} = {b | b ^ 2 ≤ u + c} \ {b | b ^ 2 ≤ u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_le.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨lt_of_not_ge h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 ≤ u} ⊆ {b | b ^ 2 ≤ u + c} := fun b (hb : b ^ 2 ≤ u) =>
    show b ^ 2 ≤ u + c by linarith
  rw [h_step_10179, measure_sdiff hsub
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [measure_ennreal_le_lem_4]; exact ENNReal.ofReal_ne_top), measure_ennreal_le_lem_4, measure_ennreal_le_lem_4, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma measure_ennreal_le_lem (u c : ℝ) (hc : 0 ≤ c) :
    volume {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = ENNReal.ofReal (2 * (√(u + c) - √u)) := by
  have h_step_10179 : {b : ℝ | u ≤ b ^ 2 ∧ b ^ 2 < u + c} = {b | b ^ 2 < u + c} \ {b | b ^ 2 < u} := by
    ext b
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, not_lt.mpr h₁⟩, fun ⟨h₁, h₂⟩ => ⟨le_of_not_gt h₂, h₁⟩⟩
  have hsub : {b : ℝ | b ^ 2 < u} ⊆ {b | b ^ 2 < u + c} := fun b (hb : b ^ 2 < u) =>
    show b ^ 2 < u + c by linarith
  rw [h_step_10179, measure_sdiff hsub
    (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    (by rw [measure_ennreal_lt_lem]; exact ENNReal.ofReal_ne_top), measure_ennreal_lt_lem, measure_ennreal_lt_lem, mul_sub,
    ENNReal.ofReal_sub _ (by positivity)]

private lemma aux_le_lem_995 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) : 0 ≤ auxDef_8839 X u := by
  have := Real.sqrt_le_sqrt (show u ≤ u + X / 27 by linarith)
  unfold auxDef_8839
  linarith

private lemma aux_le_lem_10186 {X : ℝ} (hX : 0 ≤ X) (u : ℝ) :
    auxDef_8839 X u ≤ 2 * √(X / 27) := by
  unfold auxDef_8839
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

private lemma aux_lem_22386 (X : ℝ) : MonotoneOn (auxDef_8839 X) (Iic 0) := by
  intro u (hu : u ≤ 0) v (aux_sym_6589 : v ≤ 0) huv
  simp only [auxDef_8839, Real.sqrt_eq_zero'.mpr hu, Real.sqrt_eq_zero'.mpr aux_sym_6589]
  gcongr

private lemma aux_lem_7110 {X : ℝ} (hX : 0 ≤ X) :
    AntitoneOn (auxDef_8839 X) (Ici 0) := by
  intro u (hu : 0 ≤ u) v (aux_sym_6589 : 0 ≤ v) huv
  have hc : 0 ≤ X / 27 := by positivity
  have key : √(v + X / 27) * √u ≤ √(u + X / 27) * √v := by
    rw [← Real.sqrt_mul (show 0 ≤ v + X / 27 by linarith) u,
      ← Real.sqrt_mul (show 0 ≤ u + X / 27 by linarith) v]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left huv hc])
  have hsq : (√(v + X / 27) + √u) ^ 2 ≤ (√(u + X / 27) + √v) ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ v + X / 27 by linarith), Real.sq_sqrt hu,
      Real.sq_sqrt (show 0 ≤ u + X / 27 by linarith), Real.sq_sqrt aux_sym_6589]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  unfold auxDef_8839
  linarith

private lemma aux_le_lem_5293 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 ≤ X) :
    ∃ s : ℝ, s ≤ 0 ∧ measureDef_7 σ X = fun a => auxDef_8839 X ((s - 4 * a ^ 3) / 27) := by
  rcases hσ with rfl | rfl
  · refine ⟨0, le_rfl, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ auxDef_12146 1 X} =
        {b | (0 - 4 * a ^ 3) / 27 < b ^ 2 ∧ b ^ 2 ≤ (0 - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [auxDef_12146, Int.cast_one, one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [measureDef_7, this, measure_ennreal_le_lem_2 _ _ (by positivity), ← auxDef_8839,
      ENNReal.toReal_ofReal (aux_le_lem_995 hX _)]
  · refine ⟨-X, by linarith, funext fun a => ?_⟩
    have : {b : ℝ | (a, b) ∈ auxDef_12146 (-1) X} =
        {b | (-X - 4 * a ^ 3) / 27 ≤ b ^ 2 ∧ b ^ 2 < (-X - 4 * a ^ 3) / 27 + X / 27} := by
      ext b
      simp only [auxDef_12146, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩⟩
    rw [measureDef_7, this, measure_ennreal_le_lem _ _ (by positivity), ← auxDef_8839,
      ENNReal.toReal_ofReal (aux_le_lem_995 hX _)]

private lemma aux_exists_lem_11 {X s : ℝ} (hX : 0 ≤ X) (hs : s ≤ 0) :
    ∃ c : ℝ, MonotoneOn (fun a => auxDef_8839 X ((s - 4 * a ^ 3) / 27)) (Iic c) ∧
      AntitoneOn (fun a => auxDef_8839 X ((s - 4 * a ^ 3) / 27)) (Ici c) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 4 * c ^ 3 = s := ⟨-(-s / 4) ^ (((3 : ℕ) : ℝ)⁻¹), by
    rw [neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]; ring⟩
  have hodd : Odd 3 := ⟨1, by norm_num⟩
  refine ⟨c, fun a (ha : a ≤ c) b (hb : b ≤ c) hab => ?_, fun a (ha : c ≤ a) b _ hab => ?_⟩
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr hb
    exact aux_lem_7110 hX (show (0 : ℝ) ≤ (s - 4 * b ^ 3) / 27 by linarith)
      (show (0 : ℝ) ≤ (s - 4 * a ^ 3) / 27 by linarith) (by linarith)
  · have h₁ := hodd.pow_le_pow.mpr hab
    have h₂ := hodd.pow_le_pow.mpr ha
    exact aux_lem_22386 X (show (s - 4 * b ^ 3) / 27 ≤ 0 by linarith)
      (show (s - 4 * a ^ 3) / 27 ≤ 0 by linarith) (by linarith)

theorem aux_lem_20610 : auxDef_2831 := by
  intro σ hσ V hV
  obtain ⟨s, hs, aux_sym_10077⟩ := aux_le_lem_5293 hσ hV
  have aux_sym_5102 : 2 * √(V / 27) ≤ V ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt (show 0 ≤ V / 27 by positivity), Real.sq_sqrt hV,
      Real.sqrt_nonneg (V / 27), Real.sqrt_nonneg V]
  rw [aux_sym_10077]
  exact ⟨fun a => ⟨aux_le_lem_995 hV _, (aux_le_lem_10186 hV _).trans aux_sym_5102⟩,
    aux_exists_lem_11 hV hs⟩

end AuxNs3019.AuxNs531
