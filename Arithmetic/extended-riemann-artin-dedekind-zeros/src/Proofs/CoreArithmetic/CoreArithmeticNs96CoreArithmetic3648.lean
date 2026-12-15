module

public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96

open AnalyticZeroFree

theorem core_arithmetic_prop_lem_3648 {ce c c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : ConvexMeasureNs1532.LogStruct46 ce c' B x sc h) : ConvexMeasureNs1532.LogStruct46 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.artin_galois_le_lem_1846, hs.inj_le_lem_42, hs.prop_fld_1580, (pow_le_pow_right₀ hT hc).trans hs.prop_fld_1688,
    (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.convex_measure_le_lem_1784, (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.prop_fld_1558, hs.prop_fld_1294, ?_, hs.artin_galois_le_lem_1012,
    hs.log_le_fld_68, (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.prop_fld_2206, (pow_le_pow_right₀ hG hc).trans hs.prop_fld_1084, hs.polynomial_rings_iff_lem_178, hs.prop_fld_2040⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96
