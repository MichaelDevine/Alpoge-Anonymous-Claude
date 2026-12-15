module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs342
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)

theorem log_le_lem_1272 (w : CombinatoricsGraphNs232 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.cardDef_12 Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold CombinatoricsGraphNs232.cardDef_12
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.cardDef_12 Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.cardDef_12 Y N') with h0 | hpos
    · have h_deriv_hyp_28 : (Y : ℝ) * w.cardDef_12 Y N' = 0 := by exact_mod_cast h0
      rw [h_deriv_hyp_28, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem card_exists_lem_74 (w : CombinatoricsGraphNs232 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cardDef_12 Y N' := by
  unfold CombinatoricsGraphNs232.cardDef_12
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_lt_lem).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem log_sqrt_card_le_lem_10 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.F (Setoid.ker (T.IsFinrankExistsPred28 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have det_exists_lem_30 : Setoid.ker (T.IsFinrankExistsPred28 β N' l) = Setoid.ker (T.ConvexMeasureSitesNs β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((galoisDef L).injective.eq_iff).symm
  rw [det_exists_lem_30]
  show norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (T.ConvexMeasureSitesNs β N' l)) ≤ _
  exact (T.log_sqrt_le_lem_48 w.W β hY hN l).trans (Real.sqrt_le_sqrt (log_le_lem_1272 w hY hN))

theorem log_sqrt_card_le_lem_20 (w : CombinatoricsGraphNs232 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : convexMeasureDef_312) :
    norm_integral_eq_of_measurable_lem (w.W.F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := log_sqrt_le_lem_22 w.W hY (card_exists_lem_74 w hY hN)
  have hp : (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).move g.1).CombinatoricsGraphNs34 :=
    AnalyticZeroFree.MatrixLinearNs2032.matrix_linear_prop_lem_1328 Y (w.cardDef_12 Y N') hθ g
  have hs : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).CombinatoricsGraphNs34 :=
    convex_measure_eq_lem_7592.scale (convex_measure_eq_lem_3806 _) (by exact_mod_cast hθ)
  rw [(ConvexMeasureNs210.convex_measure_eq_zero_lem_364 _ hp).2, hs.combinatorics_graph_eq_lem_2400 g.2, (convex_measure_eq_lem_3806 _).combinatorics_graph_eq_lem_6066 (by exact_mod_cast hθ),
    ← (ConvexMeasureNs210.convex_measure_eq_zero_lem_364 w.W (convex_measure_eq_lem_3806 _)).2]
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N'))) := dist_nonneg
  calc (θ : ℝ) * norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')))
      ≤ 1 * norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.W (w.artinGaloisDef_768 Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (log_le_lem_1272 w hY hN)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs342
