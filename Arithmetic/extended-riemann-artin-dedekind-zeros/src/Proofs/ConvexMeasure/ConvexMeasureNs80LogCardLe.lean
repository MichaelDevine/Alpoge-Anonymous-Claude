module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure362

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_card_le_lem_280 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (κ : ℝ≥0),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_692 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + h_step_hyp_30626) (κ * o + h_step_hyp_30626)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_eq_lem_5404
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 κ hT he hSup hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcard hr hR h_card_le_hyp_198
    hD hq hlo h_log_le_hyp_308 h_cont_hyp_160 hU h1 h_le_hyp_11280 h_step_hyp_54572 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have hS : (100 : ℝ) ≤ S := hr.prop_fld_1016
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have h_step_hyp_24564 : (κ : ℝ) ≤ 100 := by exact_mod_cast h_le_hyp_11280
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_step_hyp_2238 : ∀ α, (convexMeasureDef_692 κ P α).ConvexMeasureSitesNs2 m k₀ k₁ := by
    intro α
    obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (h_eq_hyp_8490 k hab) (by positivity)
    · intro j k
      exact h_step_hyp_54572 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [h_eq_hyp_9622 j k hj, mul_zero]
    · intro j k coeff_ne_zero_of_val_lem
      refine h_eq_hyp_1048 j k fun h0 => coeff_ne_zero_of_val_lem ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have h_step_hyp_47196 : (κ : ℝ) ≤ S₁ := by linarith
  have h_le_hyp_8556 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_le_hyp_7904 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [h_le_hyp_7904] at hle
    have h_eq_hyp_5946 : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcard hr hR' h_card_le_hyp_198 hD' hq hlo h_log_le_hyp_308 hU h_step_hyp_2238 h_step_hyp_47196 h_le_hyp_8556 h_cont_hyp_160 s

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80
