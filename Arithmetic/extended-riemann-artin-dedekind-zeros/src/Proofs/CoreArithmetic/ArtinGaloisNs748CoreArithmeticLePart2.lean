module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CardLePred12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

namespace CoreArithmeticNs3676

variable (S : CoreArithmeticNs3676 𝔏 X)

theorem core_arithmetic_le_lem_626 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {y z : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) (hz : IsCardLePred12 z)
    (hzb : IsCoreArithmeticExistsPred342 z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.wittSubspaceDef_534 n y m + S.wittSubspaceDef_534 n z m - dist n m ^ 2 / (2 * t) - S.defect n y (t • z) ≤
      S.wittSubspaceDef_534 n (y ⊞₂ z) m := by
  have h_norm_le_hyp_128 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : IsCardLePred12 (y ⊞₂ z) := by
    unfold IsCardLePred12 at *
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy, hz, add_zero]
  have h_step_hyp_18114 : IsCardLePred12 (t • z) := core_arithmetic_le_lem_5044 hz t
  have h_step_hyp_15810 : n ∈ S.Z := S.val_fld_1920 hn
  have h_step_hyp_57490 : S.R n (t • z) ∈ S.Z := S.prop_fld_256 n hn _ h_step_hyp_18114
  have h2 := S.prop_fld_608 n hn (y ⊞₂ z) (t • z) hs h_step_hyp_18114
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064] at h2
  have h3 := S.cmp n hn m hm (t • z) h_step_hyp_18114
  rw [S.convex_measure_eq_lem_1024 m hm t z hz, S.convex_measure_eq_lem_1024 n h_step_hyp_15810 t z hz, CoreArithmeticNs3666.convex_measure_eq_lem_6884, dist_comm m n] at h3
  have h4 := S.core_arithmetic_le_lem_1526 m hm (S.R n (t • z)) h_step_hyp_57490 y (y ⊞₂ z) hy hs
  rw [CoreArithmeticNs3666.convex_measure_le_lem_3588] at h4
  have h_eq_hyp_1048 := le_trans (le_abs_self _) h4
  have core_arithmetic_eq_lem_23628 : tensorLiouvilleDef_126 (y ⊞₂ z) z = norm_integral_eq_of_measurable_lem z ^ 2 + tensorLiouvilleDef_126 y z := by
    have e1 := CoreArithmeticNs3666.abs_le_lem_16 z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = norm_integral_eq_of_measurable_lem y := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090]
      exact CoreArithmeticNs3666.convex_measure_le_lem_3588 z y
    have matrix_linear_eq_lem_9940 := CoreArithmeticNs3666.convex_measure_le_lem_3988 y z
    rw [e2] at e1
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have h_mem_hyp_2498 : norm_integral_eq_of_measurable_lem z * D ≤ D ^ 2 / (2 * t) + t * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * norm_integral_eq_of_measurable_lem z ^ 2 / 2 - norm_integral_eq_of_measurable_lem z * D = (D - t * norm_integral_eq_of_measurable_lem z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * norm_integral_eq_of_measurable_lem z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * norm_integral_eq_of_measurable_lem z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * norm_integral_eq_of_measurable_lem z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h_val_lt_hyp_18 : (t : ℝ) * tensorLiouvilleDef_126 (y ⊞₂ z) z = t * norm_integral_eq_of_measurable_lem z ^ 2 + t * tensorLiouvilleDef_126 y z := by
    rw [core_arithmetic_eq_lem_23628]
    ring
  unfold wittSubspaceDef_534 defect wittSubspaceDef_534
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  linarith

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748
