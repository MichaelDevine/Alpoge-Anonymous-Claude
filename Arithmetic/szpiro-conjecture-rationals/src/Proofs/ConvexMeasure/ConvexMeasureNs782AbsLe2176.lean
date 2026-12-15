module

public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureNe

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open MeasureTheory Set Real

private theorem abs_le_lem_2176 (r δ : ℝ) (hδ : 0 ≤ δ) :
    volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} ⊆ Icc (-(r + δ)) (-r) ∪ Icc r (r + δ) := by
    rintro b ⟨h₁, h₂⟩
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb] at h₁ h₂
      exact Or.inr ⟨h₁, h₂⟩
    · rw [abs_of_neg hb] at h₁ h₂
      exact Or.inl ⟨by linarith, by linarith⟩
  calc volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ}
      ≤ volume (Icc (-(r + δ)) (-r) ∪ Icc r (r + δ)) := measure_mono hsub
    _ ≤ volume (Icc (-(r + δ)) (-r)) + volume (Icc r (r + δ)) := measure_union_le _ _
    _ = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf

private theorem abs_le_lem_2336 {a X : ℝ} (hX : 0 < X) (ha : a < 0) (h_step_hyp_5936 : X ≤ |a| ^ 3) :
    volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ≤
      ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by
  have habs : 0 < |a| := abs_pos.mpr ha.ne
  set s := |a| ^ ((3 : ℝ) / 2) with h_step_hyp_21154
  have hs : 0 < s := rpow_pos_of_pos habs _
  have det_eq_lem_132 : s ^ 2 = |a| ^ 3 := by
    rw [h_step_hyp_21154, ← rpow_natCast, ← rpow_mul habs.le]; norm_num
  have h_step_hyp_36490 : a ^ 3 = -|a| ^ 3 := by rw [abs_of_neg ha]; ring
  set δ := X / 9 * |a| ^ (-(3 : ℝ) / 2) with h_step_hyp_17576
  have h_mem_hyp_26 : δ * s = X / 9 := by
    rw [h_step_hyp_17576, h_step_hyp_21154, mul_assoc, ← rpow_add habs]; norm_num
  have hδ : 0 ≤ δ := by positivity
  set c := (4 * |a| ^ 3 - X) / 27 with h_step_hyp_13634
  have hc : 0 ≤ c := by rw [h_step_hyp_13634]; linarith
  set r := √c with h_step_hyp_7974
  have norm_le_lem_480 : r ^ 2 = c := sq_sqrt hc
  have hrs : s / 3 ≤ r := by
    rw [h_step_hyp_7974, ← sqrt_sq (by positivity : 0 ≤ s / 3)]
    exact sqrt_le_sqrt (by rw [h_step_hyp_13634, div_pow, det_eq_lem_132]; linarith)
  have hsub : {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X} ⊆ {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := by
    intro b hb
    rw [mem_ofPred_eq, h_step_hyp_36490, abs_le] at hb
    refine ⟨?_, ?_⟩
    · rw [h_step_hyp_7974, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by rw [h_step_hyp_13634]; linarith)
    · rw [← sq_le_sq₀ (abs_nonneg b) (by positivity), sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hrs hδ, sq_nonneg δ]
  calc volume {b : ℝ | |4 * a ^ 3 + 27 * b ^ 2| ≤ X}
      ≤ volume {b : ℝ | r ≤ |b| ∧ |b| ≤ r + δ} := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * δ) := abs_le_lem_2176 r δ hδ
    _ = ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) := by rw [h_step_hyp_17576]; ring_nf

private theorem abs_integral_eq_lem {X z : ℝ} (hX : 0 ≤ X) (hz : 0 < z) :
    ∫⁻ a in Iic (-z), ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) =
      ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
  have matrix_linear_eq_lem_5150 : -(3 : ℝ) / 2 < -1 := by norm_num
  have h_integrable_hyp_86 : IntegrableOn (fun x : ℝ ↦ 2 * X / 9 * |x| ^ (-(3 : ℝ) / 2)) (Ioi z) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt matrix_linear_eq_lem_5150 hz).const_mul (2 * X / 9))
      (fun x hx ↦ by rw [abs_of_pos (hz.trans hx)]) measurableSet_Ioi
  have h_integrable_hyp : IntegrableOn (fun a : ℝ ↦ 2 * X / 9 * |a| ^ (-(3 : ℝ) / 2)) (Iic (-z)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding fun x : ℝ ↦ -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simpa [Function.comp_def, neg_preimage, neg_Iic] using
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h_integrable_hyp_86
  rw [← ofReal_integral_eq_lintegral_ofReal h_integrable_hyp
    (Filter.Eventually.of_forall fun a ↦ ?_), ← integral_comp_neg_Ioi]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ 2 * X / 9 * x ^ (-(3 : ℝ) / 2))
      (fun x hx ↦ by rw [abs_neg, abs_of_pos (hz.trans hx)]), integral_const_mul,
      integral_Ioi_rpow_of_lt matrix_linear_eq_lem_5150 hz]
    norm_num
    ring
  · simp only [Pi.zero_apply]
    positivity

theorem convex_measure_lt_lem_6 : IsAbsLePred158 := by
  intro σ hσ X Z hX hXZ
  have IsConvexMeasureExistsPred82 : 0 < Z := hX.trans_le hXZ
  set z := Z ^ ((1 : ℝ) / 3) with h_step_hyp_18292
  have hz : 0 < z := rpow_pos_of_pos IsConvexMeasureExistsPred82 _
  have hz3 : z ^ 3 = Z := by
    rw [h_step_hyp_18292, ← rpow_natCast, ← rpow_mul IsConvexMeasureExistsPred82.le]; norm_num
  set T := {p : ℝ × ℝ | p.1 ≤ -z ∧ |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X} with h_step_hyp_58650
  have hTm : MeasurableSet T := by
    change MeasurableSet ({p : ℝ × ℝ | p.1 ≤ -z} ∩ {p | |4 * p.1 ^ 3 + 27 * p.2 ^ 2| ≤ X})
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsub : {p : ℝ × ℝ | p ∈ IsAbsLePred182 σ X ∧ Z < |p.1| ^ 3} ⊆ T := by
    rintro ⟨a, b⟩ ⟨⟨h₁, h₂⟩, h₃⟩
    have hD : |4 * a ^ 3 + 27 * b ^ 2| ≤ X := by
      rcases hσ with rfl | rfl
      · push_cast at h₁ h₂
        rw [abs_of_pos (by linarith)]; linarith
      · push_cast at h₁ h₂
        rw [abs_of_neg (by linarith)]; linarith
    have ha : a < 0 := by
      by_contra! ha
      rw [abs_of_nonneg ha] at h₃
      rw [abs_le] at hD
      nlinarith [sq_nonneg b]
    have hza : z < |a| := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg a) (hz3 ▸ h₃)
    exact ⟨by rw [abs_of_neg ha] at hza; linarith, hD⟩
  have artin_galois_le_lem_3434 : ∀ a : ℝ, volume (Prod.mk a ⁻¹' T) ≤
      (Iic (-z)).indicator (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := by
    intro a
    by_cases ha : a ≤ -z
    · rw [indicator_of_mem (show a ∈ Iic (-z) from ha)]
      have h_step_hyp_5936 : X ≤ |a| ^ 3 := by
        rw [abs_of_neg (by linarith)]
        nlinarith [pow_le_pow_left₀ hz.le (show z ≤ -a by linarith) 3]
      refine le_trans (measure_mono fun b hb ↦ hb.2) (abs_le_lem_2336 hX (by linarith) h_step_hyp_5936)
    · rw [indicator_of_notMem (show a ∉ Iic (-z) from ha)]
      simp [h_step_hyp_58650, ha]
  calc volume {p : ℝ × ℝ | p ∈ IsAbsLePred182 σ X ∧ Z < |p.1| ^ 3}
      ≤ volume T := measure_mono hsub
    _ = ∫⁻ a, volume (Prod.mk a ⁻¹' T) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    _ ≤ ∫⁻ a, (Iic (-z)).indicator
          (fun a ↦ ENNReal.ofReal (2 * X / 9 * |a| ^ (-(3 : ℝ) / 2))) a := lintegral_mono artin_galois_le_lem_3434
    _ = ENNReal.ofReal (4 * X / 9 * z ^ (-(1 : ℝ) / 2)) := by
      rw [lintegral_indicator measurableSet_Iic, abs_integral_eq_lem hX.le hz]
    _ ≤ ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6)) := by
      have h_eq_hyp_194 : z ^ (-(1 : ℝ) / 2) = Z ^ (-(1 : ℝ) / 6) := by
        rw [h_step_hyp_18292, ← rpow_mul IsConvexMeasureExistsPred82.le]; norm_num
      rw [h_eq_hyp_194]
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [rpow_nonneg IsConvexMeasureExistsPred82.le (-(1 : ℝ) / 6)])

end Corollaries.ConvexMeasureNs782
