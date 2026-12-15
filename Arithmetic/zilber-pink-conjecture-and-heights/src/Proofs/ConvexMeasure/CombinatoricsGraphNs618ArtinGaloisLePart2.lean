module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

namespace ConvexMeasureNs1136

theorem artin_galois_le_lem_2818 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs x R) : x ≤ FilteredRingGrading.const R := by
  intro a
  rw [FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem artin_galois_le_lem_3406 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs x R) : FilteredRingGrading.const (-R) ≤ x := by
  intro a
  rw [FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : d.D (y.convex_measure_eq_lem_126 c) = d.D y := by
  simp only [ConvexMeasureNs62.D, FilteredRingGrading.convex_measure_eq_zero_lem_412]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem abs_exists_lem_516 (hA : d.IsLogLePred30 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs1194 y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧
      y.convex_measure_eq_lem_126 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 hy.fin hδ
  have hdist : dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y ≤ 2 * δ := by
    have h1 := FilteredRingGrading.sqrt_abs_le_lem_10 hm (y.convex_measure_prop_lem δ θ hδ) (-θ)
    have h2 := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) y
    rw [dist_comm (y.convex_measure_prop_lem δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ), (hy.fin.convex_measure_prop_lem θ hδ).convex_measure_eq_lem_126 _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem log_le_lem_1444 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (h_step_hyp_14068 : 0 ≤ R) (h_step_hyp_56502 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_le_hyp_4782 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans h_step_hyp_14068 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem convex_measure_le_of_log_lem_4 {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_lt_hyp_894 : 0 < ρ) (h_mem_hyp_3278 : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (h_deg_ne_hyp : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_mem_hyp_2646 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have core_arithmetic_eq_lem_23628 : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul h_mem_hyp_3278 (hL.trans (by linarith)) h_le_hyp_4022 (by positivity)
  have val_fld_6544 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have polynomial_rings_le_lem_1128 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end ConvexMeasureNs1136

open ConvexMeasureNs1136 in
set_option maxHeartbeats 400000 in
theorem log_exists_lem_28 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      ConvexMeasureLatNs (R' + δ) w y ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (A.primeDef_126 P w) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ≤ δ ∧
        dist y z ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  have h_step_hyp_14068 : 0 ≤ R := hy.range.convex_measure_le_lem_52 hm
  have h_step_hyp_56502 : 0 ≤ R' := hz.range.convex_measure_le_lem_52 hm
  have hB0 : 0 ≤ B := (d.convex_measure_eq_zero_lem_348 hy.fin).trans hy.ht
  have h_deg_ne_hyp : 0 ≤ B' := (d.convex_measure_eq_zero_lem_348 hz.fin).trans hz.ht
  obtain ⟨h_le_hyp_10326, h_mem_hyp_3278, diff_on_diff_exists_lem_8⟩ := log_le_lem_1444 hS hδ hδ₁ h_step_hyp_14068 h_step_hyp_56502 hR hR'
  have core_arithmetic_exists_lem_828 : 0 < δ / 40 := by positivity
  obtain ⟨y', polynomial_rings_eq_lem_7266, my, CoreArithmeticNs834, matrix_exists_lem_224, mvpolyPolyMvpolyDef_202, ly, uy⟩ := abs_exists_lem_516 hA hy core_arithmetic_exists_lem_828
  obtain ⟨z', abelianHeightsDef_16, witt_subspace_eq_lem_2366, CombinatoricsGraphNs140, mvpoly_poly_tot_deg_le_lem_236, complexAnalyticDef_58, mvpolyPolyDef_976, val_eq_lem_462⟩ := abs_exists_lem_516 hA hz core_arithmetic_exists_lem_828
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
  have prod_prop_lem := hA.box y' z' (δ / 40) ρ core_arithmetic_exists_lem_828 h_norm_le_hyp_120 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_51146 h_step_hyp_8026
  have hsum := d.log_prime_eq_lem_8 core_arithmetic_exists_lem_828 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_51146 h_step_hyp_8026
  have h_le_hyp_146 : ∀ P : Nat.Primes, 0 ≤ A.suppSumDef P y' z' := fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P y' z'
  have h_log_le_hyp_12 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_sum_le_hyp_46 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.suppSumDef ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (h_log_le_hyp_12 ℓ) (h_le_hyp_146 ℓ)
  have hD0 := d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.suppSumDef ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold ConvexMeasureNs62.logPrimeSumDef_4 at prod_prop_lem; linarith
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ core_arithmetic_exists_lem_828]; linarith)
  have h_log_hyp_162 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_lt_hyp_184.le).trans (mul_le_mul_of_nonneg_right h_le_hyp_10326 (by positivity))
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
  · refine (IsRat.matrix_linear_eq_lem_3254 hA (polynomial_rings_eq_lem_7266.box abelianHeightsDef_16) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
    exact h
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have h_eq_hyp_2060 : ∑ P ∈ ω.S, A.suppSumDef P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.suppSumDef P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.suppSumDef P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.suppSumDef P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (h_le_hyp_146 P) (h_log_le_hyp_12 P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.suppSumDef ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have artin_galois_eq_lem_782 := ω.core_arithmetic_lt_of_log_prime_lem (fun P => A.suppSumDef P y' z') h_le_hyp_146 h_ideal_norm_ideal_lt_hyp_12 h_eq_hyp_2060
  have hε := convex_measure_le_of_log_lem_4 hS hδ h_lt_hyp_184 h_mem_hyp_3278 hB0 h_deg_ne_hyp hB hB' h_le_hyp_4022 diff_on_diff_exists_lem_8 hΛ
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω artin_galois_eq_lem_782 hε fun P _ hP => ?_
  have hP' : A.suppSumDef P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.convex_measure_le_of_prime_lem_20 core_arithmetic_exists_lem_828 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_51146 h_step_hyp_8026 P
  have hfK : 8 * ρ * A.suppSumDef P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have h_step_hyp_59334 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ 2 * (δ / 40) := (convex_measure_le_lem_2554 P y' y).trans matrix_exists_lem_224
  have h_ne_zero_hyp_1034 : dist (A.primeDef_126 P z') (A.primeDef_126 P z) ≤ 2 * (δ / 40) := (convex_measure_le_lem_2554 P z' z).trans mvpoly_poly_tot_deg_le_lem_236
  constructor
  · have h1 : dist (A.primeDef_126 P (y' ⊞₂ z').matrix_linear_eq_lem_3254) (A.primeDef_126 P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (convex_measure_le_lem_2554 P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.primeDef_126 P (y' ⊞₂ z')) (A.primeDef_126 P y' ⊞₂ A.primeDef_126 P z') < δ / 2 := by
      have hsq : dist (A.primeDef_126 P (y' ⊞₂ z')) (A.primeDef_126 P y' ⊞₂ A.primeDef_126 P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P y') (A.primeDef_126 P z') (A.primeDef_126 P y) (A.primeDef_126 P z)
    have := dist_triangle4 (A.primeDef_126 P (y' ⊞₂ z').matrix_linear_eq_lem_3254) (A.primeDef_126 P (y' ⊞₂ z')) (A.primeDef_126 P y' ⊞₂ A.primeDef_126 P z')
      (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z)
    linarith
  · have e1 := CoreArithmeticNs3666.abs_le_lem_16 y' z'
    have e2 := CoreArithmeticNs3666.abs_le_lem_16 (A.primeDef_126 P y') (A.primeDef_126 P z')
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at e2
    have hD := dist_nonneg (x := A.primeDef_126 P y') (y := A.primeDef_126 P z')
    have hsq : dist y' z' ^ 2 < (dist (A.primeDef_126 P y') (A.primeDef_126 P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.primeDef_126 P y') (A.primeDef_126 P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.primeDef_126 P y') (A.primeDef_126 P y) (A.primeDef_126 P z) (A.primeDef_126 P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have matrix_linear_eq_lem_12938 := dist_comm (A.primeDef_126 P z) (A.primeDef_126 P z')
    linarith

end AnalyticZeroFree
