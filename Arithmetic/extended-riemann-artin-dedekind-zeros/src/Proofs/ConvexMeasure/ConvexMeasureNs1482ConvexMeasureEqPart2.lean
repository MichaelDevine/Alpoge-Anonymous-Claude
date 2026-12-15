module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_of_log_card_lem {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_step_hyp_55370 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.ConvexMeasureNs1206 sc (Qs α) (as α)) {ζ : ∀ α, ZmodLogZmodStruct w sc (qs α) (as α)} (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    TensorLiouvilleNs16 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) S 2 (2 * tendstoDef sc 1 * √(Fintype.card σ)) := by
  have hR := convex_measure_eq_of_log_card_lem_4 (w := w) (sc := sc) hQ h_step_hyp_55370 hT hσ _J hζ
  have hM : TensorLiouvilleNs16 (core_arithmetic_prop_of_inj_lem 1 qs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (_J α).toArtinGaloisNs814.toConvexMeasureNs1988)) S 2 0 := by
    have h := convex_measure_prop_of_log_prod_lem_10 (q' := qs) (1 : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (_J α).toArtinGaloisNs814.toConvexMeasureNs1988) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ h_le_hyp_8702 hτ1 hpr
  have t := dist_triangle4 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X)
    ((core_arithmetic_prop_of_inj_lem 1 qs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (_J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
    ((core_arithmetic_prop_of_inj_lem 1 qs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (_J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X')
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X')
  rw [dist_comm] at h1
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482
