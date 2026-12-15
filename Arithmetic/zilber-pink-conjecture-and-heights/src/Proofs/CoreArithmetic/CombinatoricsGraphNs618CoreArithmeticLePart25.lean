module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Defect
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_le_lem_2552 {y x x' : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.nu_2 x) + t * v.b y (v.nu_2 x') - norm_integral_eq_of_measurable_lem y * √((defect v x' x + defect v x x') / 2) ≤
      v.b y (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) := by
  have hvol : ∀ z : FilteredRingGrading 𝔏, v.convex_measure_eq_lem_7024 (v.nu_2 z) = 0 := fun z => (v.abs_eq_zero_lem_218 z z).2.1
  have hmem : ∀ z : FilteredRingGrading 𝔏, v.nu_2 z ∈ {n ∈ v.B | v.convex_measure_eq_lem_7024 n = 0} := fun z => ⟨v.convex_measure_eq_zero_lem_1016 z, hvol z⟩
  have hp0 : v.convex_measure_eq_lem_7024 (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 x') t) = 0 :=
    (v.abs_eq_zero_lem_220.convex _ (hmem x) _ (hmem x') t ht).2
  have h_eq_hyp_8450 : (1 - t) * v.b y (v.nu_2 x) + t * v.b y (v.nu_2 x') ≤ v.b y (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 x') t) :=
    v.abs_le_lem_368 y _ _ t ht
  have hlip := abs_le_lem_266 v hy (hvol (polynomial_rings_eq_lem_2166 x x' t)) hp0
  have hgx : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (v.nu_2 x) ≤ dist (polynomial_rings_eq_lem_2166 x x' t) x := core_arithmetic_eq_zero_lem_520 v _ x
  have hgx' : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (v.nu_2 x') ≤ dist (polynomial_rings_eq_lem_2166 x x' t) x' := core_arithmetic_eq_zero_lem_520 v _ x'
  have matrix_linear_exists_lem_1318 : 0 ≤ t := ht.1
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := ht.2
  have h1 : dist x (polynomial_rings_eq_lem_2166 x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := convex_measure_le_lem_3406 x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (polynomial_rings_eq_lem_2166 x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := convex_measure_le_lem_3406 x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have h_step_hyp_57098 : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (v.nu_2 x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (polynomial_rings_eq_lem_2166 x x' t) x] at h
    linarith
  have h_step_hyp_56404 : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (v.nu_2 x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (polynomial_rings_eq_lem_2166 x x' t) x'] at h
    linarith
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (v.nu_2 x) (v.nu_2 x') (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) ht
  have h_witt_le_hyp := core_arithmetic_prop_of_tendsto_lem_2 v hx hx'
  have he := prime_le_lem_114 v hx' hx
  have matrix_linear_eq_zero_lem_1192 := prime_le_lem_114 v hx hx'
  have h_ne_hyp_304 : 0 ≤ t * (1 - t) := mul_nonneg matrix_linear_exists_lem_1318 (sub_nonneg.2 core_arithmetic_eq_lem_1284)
  have hA : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.nu_2 x) (v.nu_2 x') ^ 2) := by
    nlinarith [core_arithmetic_mem_lem_832, mul_le_mul_of_nonneg_left h_step_hyp_57098 (sub_nonneg.2 core_arithmetic_eq_lem_1284), mul_le_mul_of_nonneg_left h_step_hyp_56404 matrix_linear_exists_lem_1318]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.nu_2 x) (v.nu_2 x') ^ 2) ≤
      t * (1 - t) * (2 * (defect v x' x + defect v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) h_ne_hyp_304
  have hC : t * (1 - t) * (2 * (defect v x' x + defect v x x')) ≤ (defect v x' x + defect v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he matrix_linear_eq_zero_lem_1192) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.nu_2 (polynomial_rings_eq_lem_2166 x x' t)) (polynomial_rings_eq_lem_2166 (v.nu_2 x) (v.nu_2 x') t) ≤
      √((defect v x' x + defect v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y := by unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, h_eq_hyp_8450, h3]

theorem core_arithmetic_le_lem_1952 {y x : FilteredRingGrading 𝔏} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.integrable_integral_eq_of_tendsto_lem = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.nu_2 x) ≤ v.b y (v.nu_2 (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := core_arithmetic_le_lem_2552 v hy FilteredRingGrading.convex_measure_eq_zero_lem_854 hx ht'
  have h_eq_hyp_6910 : polynomial_rings_eq_lem_2166 (0 : FilteredRingGrading 𝔏) x (t : ℝ) = t • x := by
    rw [convex_measure_eq_lem_7098 _ _ ht']
    simp
  have core_arithmetic_eq_lem_3242 : defect v x 0 = 0 := by
    unfold defect
    rw [v.convex_measure_mem_lem_26, v.convex_measure_eq_zero_lem_268]
    simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
  have has_deriv_eq_lem_62 : defect v 0 x = 0 := by
    unfold defect
    rw [core_arithmetic_eq_zero_lem_126]
    simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, dist_comm (0 : FilteredRingGrading 𝔏) x]
  have h_step_hyp_30662 : v.b y (v.nu_2 0) = 0 := by rw [v.convex_measure_mem_lem_26, v.convex_measure_eq_zero_lem_268]
  rw [h_eq_hyp_6910, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, h_step_hyp_30662] at key
  simpa using key

end AnalyticZeroFree
