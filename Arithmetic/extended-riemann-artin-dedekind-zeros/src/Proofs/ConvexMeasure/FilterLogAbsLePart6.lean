module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.FilterLogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1560ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs722ConvexMeasureLe
public import Proofs.ConvexMeasure.FilterConvexMeasureLePart2
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem_24 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 → 0 ≤ IsMatrixLinearNePred4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    (∀ (α : MatrixLinearNs1586 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q₀ (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : towerBound → MatrixLinearNs2330 𝓔 N, MatrixLinearNs1134 X →
      5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε) - ConvexMeasureNs1482.tendstoDef sc 6 ≤
        tensorLiouvilleDef_126 ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ((IsPolynomialRingsLtPred96 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) := by
  obtain ⟨Co, co, ho⟩ := convex_measure_prop_of_log_inj_lem_10 hH
  obtain ⟨CoreArithmeticNs1612, h_step_hyp_52058, hw⟩ := log_le_lem_782 hH
  obtain ⟨PolynomialRingsNs2174, polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_23628⟩ := log_abs_le_of_inj_lem_4 hH
  obtain ⟨cs, hs⟩ := convex_measure_le_lem_164 (PolynomialRingsNs2174 + Co) Co
  obtain ⟨MatrixLinearNs356, ci, hi⟩ := log_exists_lem_46 hH (co + h_step_hyp_52058 + polynomial_rings_prop_lem_1164)
  refine ⟨Co + CoreArithmeticNs1612 + PolynomialRingsNs2174 + MatrixLinearNs356, co + h_step_hyp_52058 + polynomial_rings_prop_lem_1164 + ci + cs, ?_⟩
  generalize h_step_hyp_33144 : Co + CoreArithmeticNs1612 + PolynomialRingsNs2174 + MatrixLinearNs356 = C
  generalize h_step_hyp_53444 : co + h_step_hyp_52058 + polynomial_rings_prop_lem_1164 + ci + cs = c
  intro w sc g hE ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 h_le_hyp_6108 Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894 J h_step_hyp_58720 R hR1 h_le_hyp_668
    X hX
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have h_mem_hyp_3552 := hE.convex_measure_le_lem_1900
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hE.exp_eventually_lem_18.2.2.2.1
  have h_step_hyp_55652 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  obtain ⟨R', sc', Q', h_lt_hyp_2238, h_le_hyp_4870, h_le_hyp_972, h_exp_le_hyp_114, hω, hT, hG, hn, h_eq_hyp_7536, h_step_hyp_34116, h_le_hyp_2854, h_step_hyp_40828, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) h_step_hyp_58720 IsMatrixLinearNePred4 h_step_hyp_37910
  have hfo : ConvexMeasureNs1216 ((g.β * sc.T) ^ co) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have hfw : ConvexMeasureNs1216 ((g.β * sc.T) ^ h_step_hyp_52058) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have h_eq_hyp_2570 : ConvexMeasureNs1216 ((g.β * sc.T) ^ polynomial_rings_prop_lem_1164) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  obtain ⟨hle, h_le_hyp_4676, h_eq_hyp_2426⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420
    (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 R
    (le_trans (convex_measure_le_lem_3250 ϖ h_le_hyp_10286 (by omega)) hR1) h_le_hyp_668 R' h_le_hyp_4870 h_le_hyp_972 sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q'
    hfo h_step_hyp_40828 (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)) h_le_hyp_6108) (h_step_hyp_34116 i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) R'
    h_le_hyp_4870 h_le_hyp_972 sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q' hfw h_step_hyp_40828 K J' B hB
  have h_eq_hyp_2874 := core_arithmetic_eq_lem_23628 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj
    IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => le_trans (convex_measure_le_lem_4126 sc h_le_hyp_6108 (by omega)) (h_step_hyp_9322 i)) h_le_hyp_5894 J Q'
    (fun i => le_trans (convex_measure_le_lem_4126 sc h_le_hyp_6108 (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h_step_hyp_55652 _) h_le_hyp_6108) (h_step_hyp_34116 i))) h_step_hyp_40828 h_eq_hyp_2570 J' _ _ _ hle X B hX hB
  have polynomial_rings_eq_lem_5442 := convex_measure_le_lem_2540 ε κ m hS.ε_pos hS.card_le_lem_534 hS.prop_fld_498 hS.prop_fld_1336
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := hs sc Θ hS.core_arithmetic_le_lem_686 (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538)
  have he0 := convex_measure_le_lem_1566 sc 5
  have h_exp_le_hyp_48 := convex_measure_le_lem_1566 sc 6
  have e1 := mul_le_mul_of_nonneg_left h_le_hyp_4676 he0
  have e2 := mul_le_mul_of_nonneg_left h_eq_hyp_2426 he0
  ring_nf at h_eq_hyp_2874 hwit polynomial_rings_eq_lem_5442 polynomial_rings_eq_of_mvpoly_poly_lem_560 e1 e2 ⊢
  linarith

end ArtinDedekindLSeries.Filter
