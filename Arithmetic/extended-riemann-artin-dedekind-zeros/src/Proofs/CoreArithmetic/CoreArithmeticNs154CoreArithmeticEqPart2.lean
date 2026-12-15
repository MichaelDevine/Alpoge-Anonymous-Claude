module

public import Proofs.CoreArithmetic.CoreArithmeticNs154CoreArithmeticMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem core_arithmetic_eq_lem_22950 {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] {x : FilteredRingGrading L} {y : FilteredRingGrading L'}
    (h : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2) (A : ℝ≥0) :
    dist x (x.convex_measure_le_lem_8 A) = dist y (y.convex_measure_le_lem_8 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, FilteredRingGrading.measurable_abs_integral_le_lem_2, FilteredRingGrading.measurable_abs_integral_le_lem_2, h]

theorem core_arithmetic_le_lem_5580 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.toCoreArithmeticNs170.matrixLinearDef_1282) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).matrixLinearDef_58 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((cardDef_34 T z R).matrixLinearDef_38.step a).b q).matrixLinearDef_58 u ≤ ((cardDef_34 T z R).matrixLinearDef_38.step a).b q := by
  refine (convex_measure_ne_zero_lem_98 _ u fun v b => ?_).2.1 _ q
  simp only [cardDef_34, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (CoreArithmeticNs170.Sub.submodule_eq_lem_330 u).l_bot.le]

theorem core_arithmetic_le_lem_326 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.toCoreArithmeticNs170.matrixLinearDef_1282) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).matrixLinearDef_58 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) T z f).matrixLinearDef_38.step a).b q).matrixLinearDef_58 u ≤
      ((IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) T z f).matrixLinearDef_38.step a).b q := by
  classical
  refine core_arithmetic_le_lem_5580 _ _ _ u (fun v core_arithmetic_eq_lem_15176 b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 (ConvexMeasureNs412.core_arithmetic_le_lem_6550 _ f).ne', ConvexMeasureNs412.abs_eq_lem_736]
  exact hu s hs _

theorem core_arithmetic_eventually_lem_104 (hM : M.mass_2 = 1) {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (ϱ f : ℕ) (b : CoreArithmeticNs2430 M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 u ≤ S) →
        ∀ a q, ((b.step a).b q).matrixLinearDef_58 u ≤ (b.step a).b q) →
      FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' →
      ConvexMeasureNs876 e c (fun m => convexMeasureDef_230 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (ConvexMeasureNs1422.convexMeasureDef_436 (t • b.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f) j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ))
          ((convexMeasureDef_230 p h j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370
            (ConvexMeasureNs1422.convexMeasureDef_436 (t • b.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f
  obtain ⟨A, hA⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    core_arithmetic_eventually_lem_28 h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (convex_measure_le_lem_2900 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_6036, ConvexMeasureNs1422.convex_measure_eq_lem_6036, ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476, FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [core_arithmetic_eq_lem_22950 (ConvexMeasureNs1422.convex_measure_eq_lem_3086 _ _ _ _) A, core_arithmetic_eq_lem_22950 ((ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_4110 _ _).trans
    (ConvexMeasureNs1422.convex_measure_eq_lem_3086 _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
