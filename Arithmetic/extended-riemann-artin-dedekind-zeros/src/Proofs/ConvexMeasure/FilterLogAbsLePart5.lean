module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs162ConvexMeasure504
public import Proofs.ConvexMeasure.ConvexMeasureNs162Small
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem_10 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
      PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 1 (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  obtain ⟨LinearRecurrenceNs138, cs, hs⟩ := ConvexMeasureNs162.shift hH
  obtain ⟨CoreArithmeticNs782, cm, hm⟩ := ConvexMeasureNs162.small hH
  refine ⟨LinearRecurrenceNs138 + CoreArithmeticNs782, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q _ h_step_hyp_9322 h_le_hyp_5894 J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4
    h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := PolynomialRingsNs52.convex_measure_prop_lem_1688 (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q (fun i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) (by omega) (h_step_hyp_9322 i)) h_le_hyp_5894 J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : MatrixLinearNs1134 D := hXD.snd
  have h_eq_hyp_4572 : (PolynomialRingsNs52.card_prop_lem_8 1 (PolynomialRingsNs52.convex_measure_prop_lem_130 1 id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N₁)))).Y D = 0 := by
    show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 ((PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (D o)) = 0
    rw [one_smul]
    exact PolynomialRingsNs52.convex_measure_eq_lem_774 (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N₁)) D hD
  rw [h_eq_hyp_4572, convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at h2
  exact h2

end ArtinDedekindLSeries.Filter
