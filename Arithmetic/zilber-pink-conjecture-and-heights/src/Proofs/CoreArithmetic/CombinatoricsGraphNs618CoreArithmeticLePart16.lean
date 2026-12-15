module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Defect

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_le_lem_4730 {y x u : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u - norm_integral_eq_of_measurable_lem y * √(norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x) - norm_integral_eq_of_measurable_lem y * (s * norm_integral_eq_of_measurable_lem x) ≤
      v.b y (v.nu_2 (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have h_ne_zero_hyp_1246 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have h_le_hyp_11494 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at h_ne_zero_hyp_1246
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have primeSpectrumIdealPrimeDef : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, h_ne_zero_hyp_1246]
    exact inv_mul_cancel₀ hs0.ne'
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have h_eq_hyp_9392 : (t • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have hvx : v.convex_measure_eq_lem_7024 (v.nu_2 x) = 0 := (v.abs_eq_zero_lem_218 x x).2.1
  have hvt : v.convex_measure_eq_lem_7024 (v.nu_2 (t • u)) = 0 := (v.abs_eq_zero_lem_218 (t • u) (t • u)).2.1
  have hbt : v.b u (v.nu_2 (t • u)) = t * norm_integral_eq_of_measurable_lem u ^ 2 := by
    have h1 := core_arithmetic_eq_lem_20194 v h_eq_hyp_9392
    have h2 := v.convex_measure_eq_lem_1024 t 0 u (v.nu_2 (t • u))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h2
    rw [h2, convex_measure_eq_lem_6884] at h1
    have h3 : (t : ℝ) * (v.b u (v.nu_2 (t • u)) - t * norm_integral_eq_of_measurable_lem u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at primeSpectrumIdealPrimeDef; exact absurd primeSpectrumIdealPrimeDef zero_ne_one
    · linarith
  have he0 : 0 ≤ defect v u x := prime_le_lem_114 v hu hx
  have val_fld_5152 : dist x (t • u) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + (t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem u ^ 2 - 2 * t * tensorLiouvilleDef_126 x u := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  have h_step_hyp_49996 : (t : ℝ) * norm_integral_eq_of_measurable_lem u ^ 2 - (tensorLiouvilleDef_126 u x + defect v u x) ≤
      norm_integral_eq_of_measurable_lem u * dist (v.nu_2 x) (v.nu_2 (t • u)) := by
    have h1 : v.b u (v.nu_2 x) = tensorLiouvilleDef_126 u x + defect v u x := by rw [defect]; ring
    have h2 := (abs_le.mp (abs_le_lem_266 v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have val_fld_2332 : dist x (t • u) ^ 2 - dist (v.nu_2 x) (v.nu_2 (t • u)) ^ 2 ≤ norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x := by
    have hsq : 0 ≤ (dist (v.nu_2 x) (v.nu_2 (t • u)) - t * norm_integral_eq_of_measurable_lem u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * norm_integral_eq_of_measurable_lem u ^ 2 - (tensorLiouvilleDef_126 u x + defect v u x)) ≤
        t * (norm_integral_eq_of_measurable_lem u * dist (v.nu_2 x) (v.nu_2 (t • u))) := mul_le_mul_of_nonneg_left h_step_hyp_49996 matrix_linear_exists_lem_1318
    rw [val_fld_5152, convex_measure_eq_lem_500 x u]
    nlinarith [hsq, hm]
  have h_eq_hyp_8450 := v.abs_le_lem_368 y (v.nu_2 x) (v.nu_2 (t • u)) s hs
  have h_norm_le_hyp_172 : (t : ℝ) * tensorLiouvilleDef_126 y u ≤ v.b y (v.nu_2 (t • u)) := by
    have h := (v.convex_measure_eq_zero_lem_526 y (t • u)).1
    rw [core_arithmetic_eq_zero_lem_808 hy, core_arithmetic_eq_zero_lem_808 h_eq_hyp_9392, convex_measure_eq_lem_5064] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = polynomial_rings_eq_lem_2166 x (t • u) s := ⟨_, rfl⟩
  have h_eq_hyp_9176 : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, convex_measure_eq_lem_7098 x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ h_le_hyp_11494, one_smul]
  have h_lt_hyp_1256 : w.integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_eq_hyp_9176, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hx, hu]; ring
  have h_eq_zero_hyp_22 : (x ⊞₂ u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := convex_measure_le_lem_3406 x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := convex_measure_le_lem_3406 x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have h_le_hyp_538 : dist (v.nu_2 w) (v.nu_2 x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.abs_eq_zero_lem_218 w x).1
    rw [core_arithmetic_eq_zero_lem_808 h_lt_hyp_1256, core_arithmetic_eq_zero_lem_808 hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have h_le_hyp_1062 : dist (v.nu_2 w) (v.nu_2 (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.abs_eq_zero_lem_218 w (t • u)).1
    rw [core_arithmetic_eq_zero_lem_808 h_lt_hyp_1256, core_arithmetic_eq_zero_lem_808 h_eq_hyp_9392, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.nu_2 w) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s) ^ 2 ≤ norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x := by
    have h := convex_measure_le_lem_3406 (v.nu_2 x) (v.nu_2 (t • u)) (v.nu_2 w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left h_le_hyp_538 h1s
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left h_le_hyp_1062 hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left val_fld_2332 h1
    have h3 : 0 ≤ norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x := by positivity
    have linear_recurrence_eq_lem_844 : 0 ≤ s * s * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) := by positivity
    have coreArithmeticDef_2274 : s * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) = norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x := by
      have : s * (2 * t * defect v u x) = 2 * defect v u x * (t * s) := by ring
      rw [mul_add, this, primeSpectrumIdealPrimeDef]; ring
    calc dist (v.nu_2 w) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.nu_2 w) (v.nu_2 x) ^ 2 + s * dist (v.nu_2 w) (v.nu_2 (t • u)) ^ 2 -
            s * (1 - s) * dist (v.nu_2 x) (v.nu_2 (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.nu_2 x) (v.nu_2 (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.nu_2 x) (v.nu_2 (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) := linear_recurrence_eq_lem_320
      _ = s * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) - s * s * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) := by ring
      _ ≤ s * (norm_integral_eq_of_measurable_lem x ^ 2 + 2 * t * defect v u x) := by linarith
      _ = norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x := coreArithmeticDef_2274
  have hvp : v.convex_measure_eq_lem_7024 (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s) = 0 :=
    (v.abs_eq_zero_lem_220.convex (v.nu_2 x) ⟨v.convex_measure_eq_zero_lem_1016 x, hvx⟩ (v.nu_2 (t • u)) ⟨v.convex_measure_eq_zero_lem_1016 (t • u), hvt⟩ s hs).2
  have hvw : v.convex_measure_eq_lem_7024 (v.nu_2 w) = 0 := (v.abs_eq_zero_lem_218 w w).2.1
  have h_step_hyp_20696 : dist (v.nu_2 w) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s) ≤ √(norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.nu_2 w) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ norm_integral_eq_of_measurable_lem y := convex_measure_eq_zero_lem_728 y
  have hbw : v.b y (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (t • u)) s) - norm_integral_eq_of_measurable_lem y * √(norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x) ≤
      v.b y (v.nu_2 w) := by
    have h := (abs_le.mp (abs_le_lem_266 v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left h_step_hyp_20696 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * norm_integral_eq_of_measurable_lem x := by
    rw [h_eq_hyp_9176]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := CoreArithmeticNs3666.abs_eq_fld (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.nu_2 w) - norm_integral_eq_of_measurable_lem y * (s * norm_integral_eq_of_measurable_lem x) ≤ v.b y (v.nu_2 (x ⊞₂ u)) := by
    have matrix_linear_eq_lem_4296 : v.convex_measure_eq_lem_7024 (v.nu_2 (x ⊞₂ u)) = 0 := (v.abs_eq_zero_lem_218 (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (abs_le_lem_266 v hy hvw matrix_linear_eq_lem_4296)).2
    have h_coeff_eq_hyp_48 := (v.abs_eq_zero_lem_218 w (x ⊞₂ u)).1
    rw [core_arithmetic_eq_zero_lem_808 h_lt_hyp_1256, core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_22] at h_coeff_eq_hyp_48
    have := mul_le_mul_of_nonneg_left (h_coeff_eq_hyp_48.trans hwu) hny
    linarith
  have h_step_hyp_61312 : tensorLiouvilleDef_126 y u ≤ s * v.b y (v.nu_2 (t • u)) := by
    have h1 : tensorLiouvilleDef_126 y u = s * (t * tensorLiouvilleDef_126 y u) := by rw [← mul_assoc, mul_comm s, primeSpectrumIdealPrimeDef, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left h_norm_le_hyp_172 hs0.le
  linarith

theorem core_arithmetic_le_lem_4506 {y x u : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) :
    v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u - norm_integral_eq_of_measurable_lem y * √(2 * defect v u x) ≤ v.b y (v.nu_2 (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u -
      norm_integral_eq_of_measurable_lem y * √(norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x) - norm_integral_eq_of_measurable_lem y * (s * norm_integral_eq_of_measurable_lem x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u -
      norm_integral_eq_of_measurable_lem y * √(norm_integral_eq_of_measurable_lem x ^ 2 * s + 2 * defect v u x) - norm_integral_eq_of_measurable_lem y * (s * norm_integral_eq_of_measurable_lem x) ≤ v.b y (v.nu_2 (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact core_arithmetic_le_lem_4730 v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim matrix_linear_eq_of_mvpoly_poly_lem_12
  have h0 : (1 - 0) * v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u - norm_integral_eq_of_measurable_lem y * √(norm_integral_eq_of_measurable_lem x ^ 2 * 0 + 2 * defect v u x) -
      norm_integral_eq_of_measurable_lem y * (0 * norm_integral_eq_of_measurable_lem x) = v.b y (v.nu_2 x) + tensorLiouvilleDef_126 y u - norm_integral_eq_of_measurable_lem y * √(2 * defect v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end AnalyticZeroFree
