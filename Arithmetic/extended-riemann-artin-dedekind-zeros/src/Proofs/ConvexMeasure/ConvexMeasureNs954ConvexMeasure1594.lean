module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem convex_measure_prop_lem_1594 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem convex_measure_prop_lem_1714 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem convex_measure_exists_lem_394 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam) :
    (∃ ζ : ZmodLogZmodStruct w sc q p, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q ((1 - lam) • g'), ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧
      (∃ ζ : ZmodLogZmodStruct w sc q' ((1 - lam) • g), ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q' ((1 - lam) • g'), ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧
      (∃ ζ : ZmodLogZmodStruct w sc q ((1 - lam) • g), ConvexMeasureNs1482.AbsZmodStruct2 ζ) := by
  obtain ⟨sp, sg, h_eq_hyp_4306, -⟩ := H.convex_measure_eq_lem_2594
  obtain ⟨submoduleDef_184, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) (by positivity)
  have IsMultiplicativeSpectrumPoint := H.abelian_heights_eq_lem_2442 p sp submoduleDef_184 hp
  have h_step_hyp_62292 := H.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_1594 h_eq_hyp_4306 (1 - lam)) (convex_measure_prop_lem_1714 tg' (1 - lam)) hg'
  have MatrixLinearNs1282 := H.abelian_heights_eq_lem_2442 _ (convex_measure_prop_lem_1594 sg (1 - lam)) (convex_measure_prop_lem_1714 tg (1 - lam)) hg
  exact ⟨IsMultiplicativeSpectrumPoint.2.1, h_step_hyp_62292.2.1, MatrixLinearNs1282.2.2, h_step_hyp_62292.2.2, MatrixLinearNs1282.2.1⟩

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
