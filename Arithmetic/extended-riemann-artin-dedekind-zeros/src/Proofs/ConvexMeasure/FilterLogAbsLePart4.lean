module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1606ConvexMeasureLe
public import Proofs.ConvexMeasure.FilterLogAbsLePart5
public import Proofs.ConvexMeasure.FilterLogAbsLePart3
public import Proofs.ConvexMeasure.FilterMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
      (𝓔.Nonempty → |PolynomialRingsNs52.coreArithmeticDef_414 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) ^ 2 -
            ∑ α : MatrixLinearNs1586 κ m, sumIntegralDef sc.n (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α)| ≤ ConvexMeasureNs1482.tendstoDef sc 6) ∧
        PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : MatrixLinearNs1586 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.ConvexMeasureNs1206 sc Q₂ (IsSumZmodLePred g i₀ kl val_fld_1420 α))) →
        ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
          Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  obtain ⟨ArtinGaloisNs2926, cn, hn⟩ := log_abs_le_of_inj_lem_28 hH
  obtain ⟨CoreArithmeticNs966, cc, hc⟩ := log_abs_le_of_inj_lem_10 hH
  obtain ⟨ConvexMeasureGenNs, cl, hl⟩ := log_abs_le_of_inj_lem_26 hH
  refine ⟨ArtinGaloisNs2926 + CoreArithmeticNs966 + ConvexMeasureGenNs, cn + cc + cl, ?_⟩
  generalize h_step_hyp_33144 : ArtinGaloisNs2926 + CoreArithmeticNs966 + ConvexMeasureGenNs = C
  generalize h_step_hyp_53444 : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894 J
  refine ⟨fun coeff_ne_zero_of_val_lem => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 coeff_ne_zero_of_val_lem hinj IsMatrixLinearNePred4
      h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4
      h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J, ?_⟩
  intro N₁ h_ne_zero_hyp_1750 hN₁ hN₁' h_step_hyp_58720 ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4
    h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J N₁ hN₁
    (le_trans (convex_measure_le_lem_526 sc hS.ε_pos (by omega) (by omega)) hN₁') h_step_hyp_58720 ζ hζ

end ArtinDedekindLSeries.Filter
