module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202

theorem core_arithmetic_eq_lem_17082 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_464 P θ).convex_measure_eq_lem_2594 h η = fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_464]
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_14854 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_1882 P θ).convex_measure_eq_lem_2594 h η = fun j μ => P.convex_measure_eq_lem_2594 h η j μ - θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_1882]
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_23444 (c : ℝ≥0) (P : AbelianHeightsNs136) (h η : ℝ) : (coreArithmeticDef_1558 c P).convex_measure_eq_lem_2594 h η = c • P.convex_measure_eq_lem_2594 h η := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_1558, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem convex_measure_eq_lem_6334 (P P' : AbelianHeightsNs136) (h η : ℝ) :
    (coreArithmeticDef_1558 (1 / 2) (P + P')).convex_measure_eq_lem_2594 h η = (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + P'.convex_measure_eq_lem_2594 h η) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_1558, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_19174 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_1558 (1 / 2) (P + coreArithmeticDef_464 P θ)).convex_measure_eq_lem_2594 h η =
      (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + fun j μ => min (P.convex_measure_eq_lem_2594 h η j μ) θ) := by
  rw [convex_measure_eq_lem_6334, core_arithmetic_eq_lem_17082]

theorem core_arithmetic_eq_lem_10536 (P : AbelianHeightsNs136) (θ : ℝ≥0) (h η : ℝ) :
    (coreArithmeticDef_1558 (1 / 2) (P + coreArithmeticDef_1882 P θ)).convex_measure_eq_lem_2594 h η =
      (1 / 2 : ℝ≥0) • (P.convex_measure_eq_lem_2594 h η + fun j μ => P.convex_measure_eq_lem_2594 h η j μ - θ) := by
  rw [convex_measure_eq_lem_6334, core_arithmetic_eq_lem_14854]

variable {P P' : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ}

theorem core_arithmetic_eq_lem_5224 (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (θ : ℝ≥0) : (coreArithmeticDef_464 P θ).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_464]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [coreArithmeticDef_464, h3 j k hj]
  · refine h4 j k fun h0 => coeff_ne_zero_of_val_lem ?_
    simp [coreArithmeticDef_464, h0]

theorem core_arithmetic_eq_lem_20626 (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (θ : ℝ≥0) : (coreArithmeticDef_1882 P θ).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_1882]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [coreArithmeticDef_1882, h3 j k hj]
  · refine h4 j k fun h0 => coeff_ne_zero_of_val_lem ?_
    simp [coreArithmeticDef_1882, h0]

theorem core_arithmetic_eq_lem_21402 (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (coreArithmeticDef_1558 c P).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_1558]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [coreArithmeticDef_1558]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [coreArithmeticDef_1558, h3 j k hj]
  · refine h4 j k fun h0 => coeff_ne_zero_of_val_lem ?_
    simp [coreArithmeticDef_1558, h0]

theorem core_arithmetic_eq_lem_12646 (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (hP' : P'.ConvexMeasureSitesNs2 m k₀ k₁) : (coreArithmeticDef_1558 (1 / 2) (P + P')).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_1558, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (h_eq_hyp_8490 k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [coreArithmeticDef_1558, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [coreArithmeticDef_1558, h3 j k hj, h_eq_hyp_9622 j k hj]
  · by_cases h0 : P j k = 0
    · refine h_eq_hyp_1048 j k fun h_deriv_hyp_28 => coeff_ne_zero_of_val_lem ?_
      simp [coreArithmeticDef_1558, h0, h_deriv_hyp_28]
    · exact h4 j k h0

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1202
