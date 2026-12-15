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

theorem core_arithmetic_le_lem_6126 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {y z : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y) (hz : IsCardLePred12 z)
    (hzb : IsCoreArithmeticExistsPred342 z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.defect n y z := by
  set s := y ⊞₂ z with h_step_hyp_21154
  have mvpoly_poly_supp_mem_lem_114 : IsCardLePred12 s := by
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (1 : ℝ) : FilteredRingGrading 𝔏) y z
    have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (-1 : ℝ) : FilteredRingGrading 𝔏) y z
    simp only [FilteredRingGrading.convex_measure_eq_lem_1096] at h1 h2
    unfold IsCardLePred12 at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.prop_fld_256 n hn s mvpoly_poly_supp_mem_lem_114
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have h_eq_hyp_1778 := S.prop_fld_1100 n hn s z mvpoly_poly_supp_mem_lem_114 hz
  have log_height_finrank_log_le_lem_8 : dist s z = norm_integral_eq_of_measurable_lem y := by
    rw [h_step_hyp_21154, CoreArithmeticNs3666.convex_measure_eq_lem_5090, dist_comm]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3588 z y
  have core_arithmetic_eq_lem_9086 : dist y s = norm_integral_eq_of_measurable_lem z := by
    rw [h_step_hyp_21154]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3588 y z
  have h_step_hyp_29220 := S.prop_fld_608 n hn y s hy mvpoly_poly_supp_mem_lem_114
  have hsq := CoreArithmeticNs3666.abs_le_lem_16 y s
  have hnb : norm_integral_eq_of_measurable_lem s ^ 2 = norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem z ^ 2 + 2 * tensorLiouvilleDef_126 y z := CoreArithmeticNs3666.convex_measure_le_lem_3988 y z
  have h_le_hyp_630 : dist (S.R n s) (S.R n z) ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 := by
    rw [← log_height_finrank_log_le_lem_8]
    gcongr
  rw [core_arithmetic_eq_lem_9086] at hsq
  unfold defect wittSubspaceDef_534
  linarith

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748
