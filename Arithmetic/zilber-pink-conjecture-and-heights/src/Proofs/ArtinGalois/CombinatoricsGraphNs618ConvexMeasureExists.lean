module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart27
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1720

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs1136

theorem convex_measure_exists_lem_334 (w : CombinatoricsGraphNs232 L) (y : w.W.M.F) (c : ℝ) : w.height_2 (y.convex_measure_eq_lem_126 c) = w.height_2 y := by
  simp only [Ext.height_2, FilteredRingGrading.convex_measure_eq_zero_lem_412]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.sumDef_304 (y.step a)) c]

theorem abs_exists_lem_516 (w : CombinatoricsGraphNs232 L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' δ (R + 2 * δ) ∧ w.height_2 y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧
      y.convex_measure_eq_lem_126 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := artin_galois_eq_lem_6376 w
  obtain ⟨θ, hθ, hD⟩ := Ext.convex_measure_exists_lem_156 (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y ≤ 2 * δ := by
    have h1 := FilteredRingGrading.sqrt_abs_le_lem_10 hm (y.convex_measure_prop_lem δ θ hδ) (-θ)
    have h2 := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) y
    rw [dist_comm (y.convex_measure_prop_lem δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ), convex_measure_eq_lem_2058 w (Ext.convex_measure_eq_lem_5512 (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [convex_measure_exists_lem_334]; exact hD.trans hy.ht
  · exact ((MatrixLinearNs370.abs_le_lem_1176 hm _ hy.mean).2).trans hdist
  · intro a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem artin_galois_le_of_log_lem_8 {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_lt_hyp_894 : 0 < ρ)
    (h_mem_hyp_3278 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (h_deg_ne_hyp : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_le_hyp_4022 : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_mem_hyp_2646 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_norm_le_hyp_98 : c * ρ ≤ S * (2 * S) := mul_le_mul hc h_mem_hyp_3278 h_lt_hyp_894.le hS0.le
  have h_le_hyp_4348 : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul h_norm_le_hyp_98 (hL.trans (by linarith)) h_le_hyp_4022 (by positivity)
  have val_fld_6544 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have core_arithmetic_eq_lem_18972 : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have val_fld_4070 : 0 ≤ B + B' + c * ρ * L := by positivity
  have h_le_hyp_7720 : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN val_fld_4070 hS0.le
  have h_le_hyp_4834 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg core_arithmetic_exists_lem_828 val_fld_4070
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) h_le_hyp_7720 h_le_hyp_4834 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have polynomial_rings_le_lem_1128 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have polynomial_rings_le_lem_1056 : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have polynomial_rings_exists_lem_148 : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end ConvexMeasureNs1136

open ConvexMeasureNs1136 in
set_option maxHeartbeats 400000 in
theorem log_exists_lem_28 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.artinGaloisDef_1328 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.artinGaloisDef_1328 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ConvexMeasureLatNs (R' + δ) v y ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (w.zmodZmodDef P v) (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P z) ≤ δ ∧
        dist y z ≤ dist (w.zmodZmodDef P y) (w.zmodZmodDef P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := artin_galois_eq_lem_6376 w
  have h_step_hyp_14068 : 0 ≤ R := hy.range.convex_measure_le_lem_52 hm
  have h_step_hyp_56502 : 0 ≤ R' := hz.range.convex_measure_le_lem_52 hm
  have hB0 : 0 ≤ B := (Ext.sum_le_lem_770 (h := w.toExt) hy.fin).trans hy.ht
  have h_deg_ne_hyp : 0 ≤ B' := (Ext.sum_le_lem_770 (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by norm_num) w.val_fld_6436.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  obtain ⟨h_le_hyp_10326, h_mem_hyp_3278, diff_on_diff_exists_lem_8⟩ := log_le_lem_1444 hS hδ hδ₁ h_step_hyp_14068 h_step_hyp_56502 hR hR'
  have core_arithmetic_exists_lem_828 : 0 < δ / 40 := by positivity
  obtain ⟨y', polynomial_rings_eq_lem_7266, my, CoreArithmeticNs834, matrix_exists_lem_224, mvpolyPolyMvpolyDef_202, ly, uy⟩ := abs_exists_lem_516 w hy core_arithmetic_exists_lem_828
  obtain ⟨z', abelianHeightsDef_16, witt_subspace_eq_lem_2366, CombinatoricsGraphNs140, mvpoly_poly_tot_deg_le_lem_236, complexAnalyticDef_58, mvpolyPolyDef_976, val_eq_lem_462⟩ := abs_exists_lem_516 w hz core_arithmetic_exists_lem_828
  have h_abs_hyp_162 := le_max_left R R'
  have h_eq_hyp_6470 := le_max_right R R'
  generalize h_step_hyp_49854 : max R R' + 2 * (δ / 40) = ρ at h_le_hyp_10326 h_mem_hyp_3278 diff_on_diff_exists_lem_8
  have h_step_hyp_51146 : ConvexMeasureNs1194 y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have h_step_hyp_8026 : ConvexMeasureNs1194 z' (δ / 40) ρ := ⟨witt_subspace_eq_lem_2366.1, top_le_iff.1 (witt_subspace_eq_lem_2366.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => witt_subspace_eq_lem_2366.2.2 a (by linarith)⟩
  have hyr : ConvexMeasureExactNs y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : ConvexMeasureExactNs z' (R' + 2 * (δ / 40)) := ⟨witt_subspace_eq_lem_2366.2.1, witt_subspace_eq_lem_2366.2.2⟩
  have h_norm_le_hyp_120 : δ / 40 ≤ ρ := by linarith
  have h_lt_hyp_184 : 0 < ρ := lt_of_lt_of_le core_arithmetic_exists_lem_828 h_norm_le_hyp_120
  have fb : w.ConvexMeasureReductionNs2 (y' ⊞₂ z') := Ext.abs_le_lem_2318 (h := w.toExt) polynomial_rings_eq_lem_7266 abelianHeightsDef_16
  have key : ∀ s : Finset (CoreArithmeticNs226 L), w.height_2 (y' ⊞₂ z') + ∑ q ∈ s, w.galoisLogCardDef q * w.artinGaloisDef_154 q y' z' ρ ≤
      B + B' + w.artinGaloisDef_1328 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.val_fld_6436.box y' z' (δ / 40) ρ core_arithmetic_exists_lem_828 h_norm_le_hyp_120 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_51146 h_step_hyp_8026 (artinGaloisDef_198 w) s
      (by intro _ _ _ hq; simp [artinGaloisDef_198] at hq)
    simp only [artin_galois_exists_lem_54] at k
    linarith
  have hD0 := Ext.sum_le_lem_770 (h := w.toExt) fb
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ core_arithmetic_exists_lem_828]; linarith)
  have h_log_hyp_162 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_lt_hyp_184.le).trans (mul_le_mul_of_nonneg_right h_le_hyp_10326 (by positivity))
  have h_log_hyp_362 : w.artinGaloisDef_1328 * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.artinGaloisDef_1328 * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_log_hyp_162 hc0
  have h_eq_hyp_8354 : (y ⊞₂ z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy.mean, hz.mean]; ring
  have h_ne_zero_hyp_1932 : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((MatrixLinearNs370.abs_le_lem_1176 hm (y' ⊞₂ z') h_eq_hyp_8354).1).trans h_ne_zero_hyp_1932
  have h_step_hyp_24182 : |(y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem| ≤ 4 * (δ / 40) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]; have := abs_add_le y'.integrable_integral_eq_of_tendsto_lem z'.integrable_integral_eq_of_tendsto_lem; linarith
  have artin_galois_eq_lem_9418 : z' ≤ FilteredRingGrading.const (R' + 2 * (δ / 40)) := artin_galois_le_lem_2818 hzr
  have h_step_hyp_49186 : FilteredRingGrading.const (-(R' + 2 * (δ / 40))) ≤ z' := artin_galois_le_lem_3406 hzr
  have h_mem_hyp_3636 : (y' ⊞₂ z').matrix_linear_eq_lem_3254 = (y' ⊞₂ z').convex_measure_eq_lem_126 (-(y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem) := rfl
  have matrix_linear_mem_lem_2736 := abs_le.1 h_step_hyp_24182
  have hlo : y.convex_measure_eq_lem_126 (-(R' + δ)) ≤ (y' ⊞₂ z').matrix_linear_eq_lem_3254 := by
    rw [h_mem_hyp_3636]; intro a
    have h1 : y'.convex_measure_eq_lem_126 (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_4738]; exact FilteredRingGrading.matrix_linear_subset_lem_60 le_rfl h_step_hyp_49186
    have e1 := h1 (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem)
    have e2 := ly (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem + (R' + 2 * (δ / 40)))
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem) := e1
  have hhi : (y' ⊞₂ z').matrix_linear_eq_lem_3254 ≤ y.convex_measure_eq_lem_126 (R' + δ) := by
    rw [h_mem_hyp_3636]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.convex_measure_eq_lem_126 (R' + 2 * (δ / 40)) := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_4738]; exact FilteredRingGrading.matrix_linear_subset_lem_60 le_rfl artin_galois_eq_lem_9418
    have e1 := h1 (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem)
    have e2 := uy (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem - (R' + 2 * (δ / 40)))
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem)
        ≤ y'.step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').matrix_linear_eq_lem_3254, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.matrix_linear_eq_lem_3254 (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ w.artinGaloisDef_1328 * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
    exact h
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then w.artinGaloisDef_154 (w.convexMeasureDef_482 P hP) y' z' ρ else 0 with hf
  have core_arithmetic_eq_zero_lem_46 : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (artin_galois_le_lem_2682 w _ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_lt_hyp_184).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.IsMultiplicativeSpectrumPoint := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.IsMultiplicativeSpectrumPoint), f P = w.artinGaloisDef_154 (w.convexMeasureDef_482 P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (CoreArithmeticNs226 L) := ω.S.attach.image fun P => w.convexMeasureDef_482 P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.convexMeasureDef_482 a.1 (hSp a.1 a.2) = w.convexMeasureDef_482 b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : CoreArithmeticNs226 L => q.1.P) hab)
  have h_step_hyp_33036 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.galoisLogCardDef q * w.artinGaloisDef_154 q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.galoisLogCardDef (w.convexMeasureDef_482 P.1 (hSp P.1 P.2)) * w.artinGaloisDef_154 (w.convexMeasureDef_482 P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.galoisLogCardDef (w.convexMeasureDef_482 P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.galoisLogCardDef q * w.artinGaloisDef_154 q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have h_eq_hyp_2060 : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.artinGaloisDef_1328 * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [h_step_hyp_33036]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have artin_galois_eq_lem_782 := ω.core_arithmetic_lt_of_log_prime_lem f core_arithmetic_eq_zero_lem_46 h_ideal_norm_ideal_lt_hyp_12 h_eq_hyp_2060
  have hε := artin_galois_le_of_log_lem_8 hS hδ h_lt_hyp_184 h_mem_hyp_3278 hB0 h_deg_ne_hyp hB hB' h_le_hyp_4022 diff_on_diff_exists_lem_8 hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω artin_galois_eq_lem_782 hε fun P h_step_hyp_36616 hP => ?_
  have h_eq_hyp_4588 := hSp P h_step_hyp_36616
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P h_eq_hyp_4588] at hP'
  obtain ⟨-, hb1, hb2⟩ := artin_galois_le_lem_2682 w (w.convexMeasureDef_482 P h_eq_hyp_4588) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_lt_hyp_184
  simp only [artin_galois_eq_of_prime_lem_52 w h_eq_hyp_4588]
  have hfK : 8 * ρ * w.artinGaloisDef_154 (w.convexMeasureDef_482 P h_eq_hyp_4588) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_step_hyp_59334 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y) ≤ 2 * (δ / 40) :=
    (ConvexMeasureReductionNs.convex_measure_le_lem_2554 (h := w.toConvexMeasureReductionNs) (p := w.convexMeasureDef_482 P h_eq_hyp_4588) y' y).trans matrix_exists_lem_224
  have h_ne_zero_hyp_1034 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) ≤ 2 * (δ / 40) :=
    (ConvexMeasureReductionNs.convex_measure_le_lem_2554 (h := w.toConvexMeasureReductionNs) (p := w.convexMeasureDef_482 P h_eq_hyp_4588) z' z).trans mvpoly_poly_tot_deg_le_lem_236
  constructor
  · have h1 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z').matrix_linear_eq_lem_3254) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (ConvexMeasureReductionNs.convex_measure_le_lem_2554 (h := w.toConvexMeasureReductionNs) (p := w.convexMeasureDef_482 P h_eq_hyp_4588) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z'))
        (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y' ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') < δ / 2 := by
      have hsq : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z'))
          (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y' ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
      (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z)
    have := dist_triangle4 (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z').matrix_linear_eq_lem_3254) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z'))
      (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y' ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
      (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z)
    have h_eq_hyp_9622 : dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y' ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
        (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) ≤
        dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y) +
          dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) := h3
    show dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) (y' ⊞₂ z').matrix_linear_eq_lem_3254)
      (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y ⊞₂ w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (y := w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
    have hsq : dist y' z' ^ 2 < (dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y') (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y)
      (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have matrix_linear_eq_lem_12938 := dist_comm (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z')
    show dist y z ≤ dist (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) y) (w.primeDef_126 (w.convexMeasureDef_482 P h_eq_hyp_4588) z) + δ
    linarith

end AnalyticZeroFree.Field.Quantitative
