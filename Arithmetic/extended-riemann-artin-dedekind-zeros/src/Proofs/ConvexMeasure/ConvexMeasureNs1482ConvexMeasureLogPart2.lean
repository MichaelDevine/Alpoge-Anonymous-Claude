module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1840ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs274ConvexMeasure1744

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_of_log_lem_46 (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q] [NeZero Q'] (J : w.ConvexMeasureNs1206 sc Q a)
    (J' : w.ConvexMeasureNs1206 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : IsTendstoEqPred20 sc) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (zmodZmodDef_162 Q Q') J.toArtinGaloisNs814.toConvexMeasureNs1988 J'.toArtinGaloisNs814.toConvexMeasureNs1988 (tendstoDef sc 1) := by
  exact ConvexMeasureNs1002.convex_measure_prop_lem_308 hab J J' hQ hT

theorem convex_measure_prop_of_log_lem_58 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.ConvexMeasureNs1206 sc Q a)
    (h_step_hyp_60576 : w.ConvexMeasureNs1206 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a)
    {ζ : ZmodLogZmodStruct w sc q b} (hζ : AbsZmodStruct2 ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) :
    Le (zmodZmodDef_162 Q q) J.toArtinGaloisNs814.toConvexMeasureNs1988 ζ.toConvexMeasureNs1988 (tendstoDef sc 1) := by
  exact ConvexMeasureNs1840.convex_measure_prop_of_log_lem_68 hab J h_step_hyp_60576 hQ₂ h_log_le_hyp_482 h_step_hyp_13320 hζ hQ h_step_hyp_55370 hT

theorem matrix_linear_le_of_matrix_det_lem_30 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.ConvexMeasureNs1206 sc Q a)
    (_J' : w.ConvexMeasureNs1206 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a) {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q' b}, AbsZmodStruct2 ζ → AbsZmodStruct2 ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → IsTendstoEqPred20 sc →
    Le (zmodZmodDef_162 q q') ζ.toConvexMeasureNs1988 ζ'.toConvexMeasureNs1988 (tendstoDef sc 2) := by
  exact ConvexMeasureNs274.log_le_lem_402

end ArtinDedekindLSeries.ConvexMeasureNs1482
