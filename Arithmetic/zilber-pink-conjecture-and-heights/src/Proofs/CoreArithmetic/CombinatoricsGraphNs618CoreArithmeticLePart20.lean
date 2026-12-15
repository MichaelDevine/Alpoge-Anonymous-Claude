module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Defect

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_le_lem_232 {x u : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu0 : u ≠ 0)
    (h : defect v u x = 0) {T : ℝ≥0} (val_fld_2864 : 0 < T) (hT : norm_integral_eq_of_measurable_lem x ≤ T * norm_integral_eq_of_measurable_lem u) :
    dist x (T • u) ^ 2 - dist (v.nu_2 x) (v.nu_2 (T • u)) ^ 2 ≤ norm_integral_eq_of_measurable_lem x ^ 2 := by
  have h_step_hyp_98 : (T • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have hn : 0 < norm_integral_eq_of_measurable_lem u := lt_of_le_of_ne (convex_measure_eq_zero_lem_728 u) (fun h0 => hu0 (convex_measure_iff_lem_82.mp h0.symm))
  have h_lt_hyp_1728 : (0 : ℝ) < T := val_fld_2864
  have h_step_hyp_6868 : v.b u (v.nu_2 (T • u)) = T * norm_integral_eq_of_measurable_lem u ^ 2 := by
    have h1 := v.convex_measure_eq_lem_1024 T 0 u (v.nu_2 (T • u))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, core_arithmetic_eq_lem_20194 v h_step_hyp_98, convex_measure_eq_lem_6884] at h1
    have h2 : (T : ℝ) * v.b u (v.nu_2 (T • u)) = (T : ℝ) * (T * norm_integral_eq_of_measurable_lem u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ h_lt_hyp_1728.ne' h2
  have hbx : v.b u (v.nu_2 x) = tensorLiouvilleDef_126 u x := by unfold defect at h; linarith
  have hl := abs_le_lem_266 v hu (v.abs_eq_zero_lem_218 x x).2.1 (v.abs_eq_zero_lem_218 (T • u) (T • u)).2.1
  rw [hbx, h_step_hyp_6868] at hl
  have hA := (abs_le.mp hl).1
  have hcs : tensorLiouvilleDef_126 u x ≤ norm_integral_eq_of_measurable_lem u * norm_integral_eq_of_measurable_lem x := le_trans (le_abs_self _) (abs_le_lem_606 u x)
  have hB : 0 ≤ (T : ℝ) * norm_integral_eq_of_measurable_lem u ^ 2 - tensorLiouvilleDef_126 u x := by nlinarith [convex_measure_eq_zero_lem_728 x]
  have hD : dist x (T • u) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + (T : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem u ^ 2 - 2 * T * tensorLiouvilleDef_126 u x := by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x u]; ring
  have hAB : (T : ℝ) * norm_integral_eq_of_measurable_lem u ^ 2 - tensorLiouvilleDef_126 u x ≤ norm_integral_eq_of_measurable_lem u * dist (v.nu_2 x) (v.nu_2 (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : norm_integral_eq_of_measurable_lem u ^ 2 * ((T : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem u ^ 2 - 2 * T * tensorLiouvilleDef_126 u x) ≤
      norm_integral_eq_of_measurable_lem u ^ 2 * dist (v.nu_2 x) (v.nu_2 (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (tensorLiouvilleDef_126 u x)]
  have core_arithmetic_eq_of_matrix_lem_356 := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem core_arithmetic_le_lem_3914 {x u : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0) (hu0 : u ≠ 0)
    (h : defect v u x = 0) {T : ℝ} (val_fld_5822 : 1 ≤ T) (hT : norm_integral_eq_of_measurable_lem x ≤ T * norm_integral_eq_of_measurable_lem u) :
    dist (v.nu_2 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * norm_integral_eq_of_measurable_lem x ^ 2 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_eq_hyp_5220 : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T val_fld_2864.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr val_fld_2864.le, inv_le_one_of_one_le₀ val_fld_5822⟩
  have h_step_hyp_98 : (T.toNNReal • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have hg : (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [convex_measure_eq_lem_7098 _ _ hs, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, hx, h_step_hyp_98]; ring
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) (v.nu_2 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹)) (v.nu_2 x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.abs_eq_zero_lem_218 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹) x).1
    rw [core_arithmetic_eq_zero_lem_808 hg, core_arithmetic_eq_zero_lem_808 hx, dist_comm (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹) x,
      convex_measure_mem_lem_296 _ _ hs] at this
    exact this
  have h2 : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹)) (v.nu_2 (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.abs_eq_zero_lem_218 (polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [core_arithmetic_eq_zero_lem_808 hg, core_arithmetic_eq_zero_lem_808 h_step_hyp_98, convex_measure_eq_lem_434 _ _ hs] at this
    exact this
  have val_fld_2332 := core_arithmetic_le_lem_232 v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr val_fld_2864)
    (by rw [h_eq_hyp_5220]; exact hT)
  have matrix_linear_eq_lem_2406 := mul_self_le_mul_self dist_nonneg h1
  have norm_le_lem_26 := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have h_step_hyp_27264 := mul_le_mul_of_nonneg_left val_fld_2332 hss
  have hA := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406 hs1
  have hC := mul_le_mul_of_nonneg_left norm_le_lem_26 hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * norm_integral_eq_of_measurable_lem x ^ 2 := by positivity
  nlinarith

theorem core_arithmetic_le_lem_1112 {p p' u : FilteredRingGrading 𝔏} (hp : p.integrable_integral_eq_of_tendsto_lem = 0) (hp' : p'.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0)
    (h : defect v u p = 0) (h' : defect v u p' = 0) :
    dist (v.nu_2 (p ⊞₂ u)) (v.nu_2 (p' ⊞₂ u)) ≤ dist (v.nu_2 p) (v.nu_2 p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852]
  have hn : 0 < norm_integral_eq_of_measurable_lem u := lt_of_le_of_ne (convex_measure_eq_zero_lem_728 u) (fun h0 => hu0 (convex_measure_iff_lem_82.mp h0.symm))
  have hbound : ∀ {x : FilteredRingGrading 𝔏}, x.integrable_integral_eq_of_tendsto_lem = 0 → defect v u x = 0 → ∀ T : ℝ, 1 ≤ T → norm_integral_eq_of_measurable_lem x ≤ T * norm_integral_eq_of_measurable_lem u →
      dist (v.nu_2 (x ⊞₂ u)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * norm_integral_eq_of_measurable_lem x := by
    intro x hx hd T val_fld_5822 hT
    have val_fld_2864 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr val_fld_2864.le, inv_le_one_of_one_le₀ val_fld_5822⟩
    have mvpoly_poly_tot_deg_le_lem_206 : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ val_fld_2864.le, NNReal.coe_one]
      exact inv_mul_cancel₀ val_fld_2864.ne'
    have h_eq_hyp_6910 : polynomial_rings_eq_lem_2166 x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [convex_measure_eq_lem_7098 _ _ hs, smul_smul, mvpoly_poly_tot_deg_le_lem_206, one_smul]
    have h_step_hyp_47996 := core_arithmetic_le_lem_3914 v hx hu hu0 hd val_fld_5822 hT
    rw [h_eq_hyp_6910] at h_step_hyp_47996
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).integrable_integral_eq_of_tendsto_lem = 0 := by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hx, hu]; ring
    have prod_prop_lem : (x ⊞₂ u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hu]; ring
    have h1 : dist (v.nu_2 (x ⊞₂ u)) (v.nu_2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * norm_integral_eq_of_measurable_lem x := by
      have := (v.abs_eq_zero_lem_218 (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [core_arithmetic_eq_zero_lem_808 prod_prop_lem, core_arithmetic_eq_zero_lem_808 hc] at this
      refine this.trans ((convex_measure_eq_lem_7224 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := CoreArithmeticNs3666.abs_eq_fld (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.nu_2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * norm_integral_eq_of_measurable_lem x := by
      have := Real.sqrt_le_sqrt h_step_hyp_47996
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 x)] at this
    calc dist (v.nu_2 (x ⊞₂ u)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.nu_2 (x ⊞₂ u)) (v.nu_2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.nu_2 ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * norm_integral_eq_of_measurable_lem x + √(T⁻¹) * norm_integral_eq_of_measurable_lem x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * norm_integral_eq_of_measurable_lem x := by ring
  have h_eq_hyp_1326 : ∀ T : ℝ, max 1 (max (norm_integral_eq_of_measurable_lem p / norm_integral_eq_of_measurable_lem u) (norm_integral_eq_of_measurable_lem p' / norm_integral_eq_of_measurable_lem u)) ≤ T →
      dist (v.nu_2 (p ⊞₂ u)) (v.nu_2 (p' ⊞₂ u)) ≤
        dist (v.nu_2 p) (v.nu_2 p') + (T⁻¹ + √(T⁻¹)) * (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem p') := by
    intro T hT
    have val_fld_5822 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have val_fld_2864 : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr val_fld_2864.le, inv_le_one_of_one_le₀ val_fld_5822⟩
    have h_prime_mem_hyp_6 : norm_integral_eq_of_measurable_lem p ≤ T * norm_integral_eq_of_measurable_lem u := by
      have : norm_integral_eq_of_measurable_lem p / norm_integral_eq_of_measurable_lem u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have h_le_hyp_2776 : norm_integral_eq_of_measurable_lem p' ≤ T * norm_integral_eq_of_measurable_lem u := by
      have : norm_integral_eq_of_measurable_lem p' / norm_integral_eq_of_measurable_lem u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have mvpoly_poly_eq_lem_1986 := hbound hp h T val_fld_5822 h_prime_mem_hyp_6
    have polynomial_rings_eq_lem_4406 := hbound hp' h' T val_fld_5822 h_le_hyp_2776
    have polynomial_rings_eq_lem_3516 := convex_measure_le_lem_1080 (v.nu_2 p) (v.nu_2 (T.toNNReal • u)) (v.nu_2 p') (v.nu_2 (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at polynomial_rings_eq_lem_3516
    have core_arithmetic_exists_lem_828 := dist_nonneg (x := v.nu_2 p) (y := v.nu_2 p')
    have artin_galois_eq_lem_3870 := mul_nonneg hs.1 core_arithmetic_exists_lem_828
    calc dist (v.nu_2 (p ⊞₂ u)) (v.nu_2 (p' ⊞₂ u))
        ≤ dist (v.nu_2 (p ⊞₂ u)) (polynomial_rings_eq_lem_2166 (v.nu_2 p) (v.nu_2 (T.toNNReal • u)) T⁻¹) +
          dist (polynomial_rings_eq_lem_2166 (v.nu_2 p) (v.nu_2 (T.toNNReal • u)) T⁻¹) (polynomial_rings_eq_lem_2166 (v.nu_2 p') (v.nu_2 (T.toNNReal • u)) T⁻¹) +
          dist (polynomial_rings_eq_lem_2166 (v.nu_2 p') (v.nu_2 (T.toNNReal • u)) T⁻¹) (v.nu_2 (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * norm_integral_eq_of_measurable_lem p + (1 - T⁻¹) * dist (v.nu_2 p) (v.nu_2 p') +
          (T⁻¹ + √(T⁻¹)) * norm_integral_eq_of_measurable_lem p' := by
          rw [dist_comm (polynomial_rings_eq_lem_2166 (v.nu_2 p') (v.nu_2 (T.toNNReal • u)) T⁻¹) (v.nu_2 (p' ⊞₂ u))]
          exact add_le_add (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516) polynomial_rings_eq_lem_4406
      _ ≤ dist (v.nu_2 p) (v.nu_2 p') + (T⁻¹ + √(T⁻¹)) * (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.nu_2 p) (v.nu_2 p') + (T⁻¹ + √(T⁻¹)) * (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem p')) atTop
      (𝓝 (dist (v.nu_2 p) (v.nu_2 p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem p')).const_add (dist (v.nu_2 p) (v.nu_2 p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, h_eq_hyp_1326⟩)

end AnalyticZeroFree
