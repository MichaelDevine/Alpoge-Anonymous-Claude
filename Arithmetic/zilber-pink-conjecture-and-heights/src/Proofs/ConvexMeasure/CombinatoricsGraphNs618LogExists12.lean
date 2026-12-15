module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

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

theorem log_exists_lem_12 {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, h_eq_hyp_5348⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, abs_exists_lem_270⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, matrix_det_le_of_cont_lem⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← h_eq_hyp_5348]
  have h_le_hyp_11494 : 0 < σ := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h_le_hyp_4022 : 0 ≤ L := h_eq_hyp_5348 ▸ Real.log_nonneg core_arithmetic_eq_lem_1284
  have h_exp_hyp_44 : Real.exp L = σ / δ := h_eq_hyp_5348 ▸ Real.exp_log (by positivity)
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_lt_hyp_880 : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [abs_exists_lem_270]; push_cast; linarith
  have h_mem_hyp_2372 : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [abs_exists_lem_270]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast schemes_curves_mem_lem_272
  have ha0 : 0 < a := by rw [matrix_det_le_of_cont_lem]; positivity
  have matrix_linear_eq_lem_2406 : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [matrix_det_le_of_cont_lem, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, schemes_curves_mem_lem_272, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [matrix_linear_eq_lem_2406]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, matrix_linear_eq_lem_2406]
    have h_ne_zero_hyp_1294 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, h_exp_hyp_44] at this
      nlinarith
    have core_arithmetic_eq_lem_17526 : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have h_exp_le_hyp_132 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, h_exp_hyp_44]
        ring
      linarith
    have h_le_hyp_14880 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have h_eq_hyp_5498 : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have h_le_hyp_11230 : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have matrix_linear_exists_lem_1318 : 0 < t := by positivity
    have h_abs_lt_hyp_28 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [h_le_hyp_11230]; ring
    rw [h_abs_lt_hyp_28]
    have val_fld_1674 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have matrix_linear_eq_lem_6442 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [matrix_det_le_of_cont_lem]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem prime_le_of_log_lem_2 (hA : d.IsLogLePred30 2000) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : norm_integral_eq_of_measurable_lem (A.F x) ≤ σ) :
    ∃ y, IsRat d y (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)) ∧ dist y (A.F x) ≤ δ ∧
      ∀ P : Nat.Primes, dist (A.primeDef_126 P y) ((A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, schemes_curves_mem_lem_272, polynomial_rings_eq_lem_148, hra⟩ := log_exists_lem_12 hσ hδ hδ₁
  have hm : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  have h_eq_hyp_8354 : (A.F x).integrable_integral_eq_of_tendsto_lem = 0 := ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (convex_measure_eq_lem_858 hx)
  have h_abs_le_hyp_62 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have h_step_hyp_7168 : (a' : ℝ) = a := rfl
  have h_lt_hyp_2124 : 0 < a' := by rw [← NNReal.coe_pos, h_step_hyp_7168]; exact ha0
  obtain ⟨hfin, hD⟩ := hA.coreArithmeticDef_2316 x (δ / 3) 0 h_abs_le_hyp_62 a' hx
  set z := ((A.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62).convex_measure_le_lem_8 a' with hz
  have hR : ConvexMeasureExactNs z (a' : ℝ) := convex_measure_eq_lem_1712 a' _
  have log_height_finrank_le_lem_62 := IsRat.matrix_linear_eq_lem_3254 hA hfin hR
  have h_step_hyp_26082 : dist (A.F x) ((A.F x).convex_measure_le_lem_8 a') ≤ δ / 2 := by
    have h := ConvexMeasureExactNs2.convex_measure_le_lem_1708 (convex_measure_eq_lem_3174 hx) hn h_lt_hyp_2124 schemes_curves_mem_lem_272
    rw [h_step_hyp_7168] at h
    have h2 : dist (A.F x) ((A.F x).convex_measure_le_lem_8 a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h polynomial_rings_eq_lem_148
    nlinarith [dist_nonneg (x := A.F x) (y := (A.F x).convex_measure_le_lem_8 a')]
  have h_eq_hyp_7540 : dist ((A.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62) (A.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) h_abs_le_hyp_62 (A.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (A.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((A.F x).convex_measure_le_lem_8 a') ≤ δ / 3 := by
      have := (FilteredRingGrading.abs_integral_eq_lem_10 a').dist_le_mul ((A.F x).convex_measure_prop_lem (δ / 3) 0 h_abs_le_hyp_62) (A.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans h_eq_hyp_7540
    have h2 := dist_triangle z ((A.F x).convex_measure_le_lem_8 a') (A.F x)
    rw [dist_comm ((A.F x).convex_measure_le_lem_8 a')] at h2
    linarith
  obtain ⟨hc1, norm_le_lem_26⟩ := MatrixLinearNs370.abs_le_lem_1176 hm z h_eq_hyp_8354
  have hyx : dist z.matrix_linear_eq_lem_3254 (A.F x) ≤ δ := by linarith
  refine ⟨z.matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ ?_, hyx, fun P => ?_⟩
  · rw [h_step_hyp_7168]; linarith
  · have : norm_integral_eq_of_measurable_lem (A.F x) + δ / 3 ≤ σ + 1 := by linarith
    linarith
  · rw [← MatrixLinearNs110.witt_subspace_eq_of_prime_lem_82 (A := A) P hx]
    exact (convex_measure_le_lem_2554 P _ _).trans hyx

theorem prime_le_of_log_lem (hA : d.IsLogLePred30 2000) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ σ ^ 2) :
    ∃ y, IsRat d y (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)) ∧ dist y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ δ ∧
      ∀ P : Nat.Primes, dist (A.primeDef_126 P y) (IsMvpolyPolyIdealEqZeroPred12 (A.res P) Z) ≤ δ := by
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ σ := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ^ 2 ≤ σ ^ 2 := by rw [convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact prime_le_of_log_lem_2 hA (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82) hσ hδ hδ₁ hn

theorem prime_le_of_log_lem_6 (hA : d.IsLogLePred30 2000) (I : Finset CombinatoricsGraphNs16) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ σ) :
    ∃ y, IsRat d y (20 * σ * (1 + Real.log (σ / δ))) (2000 * (σ + 1)) ∧ dist y (convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ δ ∧
      ∀ P : Nat.Primes, dist (A.primeDef_126 P y) (convexMeasureDef_424 (A.res P) I) ≤ δ := by
  exact prime_le_of_log_lem_2 hA (convex_measure_eq_lem_3806 I) hσ hδ hδ₁ hn

end AnalyticZeroFree
