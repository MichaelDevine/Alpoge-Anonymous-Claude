module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart4
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem combinatorics_graph_eq_zero_of_disjoint_abs_lem {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : ℕ → X) :
    ∀ N, MatrixLinearNs370.abs_eq_zero_lem_246 u N = CoreArithmeticNs3666.abs_eq_zero_lem_246 u N
  | 0 => rfl
  | N + 1 => by rw [MatrixLinearNs370.abs_eq_zero_lem_246, CoreArithmeticNs3666.abs_eq_zero_lem_246, combinatorics_graph_eq_zero_of_disjoint_abs_lem u N]

theorem combinatorics_graph_eq_zero_of_disjoint_lem {A : MatrixLinearNs110} {I I' : Finset CombinatoricsGraphNs16} {y : A.M.F} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hy : ConvexMeasureConeNs26 I y) (hx : x.ConvexMeasureNs1992 I') (hxp : x.CombinatoricsGraphNs34) (hd : Disjoint I I') : tensorLiouvilleDef_126 y (A.F x) = 0 := by
  rw [convex_measure_eq_lem_500]
  exact convex_measure_eq_zero_of_disjoint_lem_2 (W := A.toConvexMeasureNs210) hd.symm (convex_measure_eq_lem_858 hxp) (disjoint_exists_lem_46 hx) hy

theorem combinatorics_graph_le_of_prime_disjoint_lem {A : MatrixLinearNs110} (P : Nat.Primes) {I I' : Finset CombinatoricsGraphNs16} {y : A.M.F} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hy : ConvexMeasureConeNs26 I y) (hx : x.ConvexMeasureNs1992 I') (hxp : x.CombinatoricsGraphNs34) (hd : Disjoint I I') :
    tensorLiouvilleDef_126 ((A.res P).F x) (A.primeDef_126 P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := disjoint_exists_lem_14 hd ∅
  have hfix : ∀ i, σ i • A.primeDef_126 P y = A.primeDef_126 P y := by
    intro i
    rw [← convex_measure_eq_lem_3732]
    congr 1
    refine hy (σ i) (I' ∪ J i) (CombinatoricsGraphNs702.renaming (hc.convex_measure_eq_lem_6174 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.core_arithmetic_eq_lem_5888 i)).symm
  have hip : ∀ i, tensorLiouvilleDef_126 (σ i • (A.res P).F x) (A.primeDef_126 P y) = tensorLiouvilleDef_126 ((A.res P).F x) (A.primeDef_126 P y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6266]
  have hc' : ConvexMeasureConeNs28 ∅ I' σ J :=
    { disjoint_fld := Finset.disjoint_empty_left _
      convex_measure_eq_lem_6174 := hc.convex_measure_eq_lem_6174
      core_arithmetic_eq_lem_5888 := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.core_arithmetic_eq_lem_5888 k)
      lin_indep_submodule_disjoint_exists_lem := hc.lin_indep_submodule_disjoint_exists_lem }
  refine convex_measure_le_lem_3998 (D := norm_integral_eq_of_measurable_lem ((A.res P).F x) * norm_integral_eq_of_measurable_lem (A.primeDef_126 P y)) fun N hN => ?_
  have hsum := sum_le_lem_1212 (fun i => σ i • (A.res P).F x) N (A.primeDef_126 P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [abs_eq_lem_1392] at hsum
  have hn := convex_measure_le_lem_514 (X := (A.res P).M.F) hc' (convex_measure_eq_lem_858 (W := A.res P) hxp)
    (disjoint_exists_lem_46 (W := A.res P) hx) hN
  calc (N : ℝ) * tensorLiouvilleDef_126 ((A.res P).F x) (A.primeDef_126 P y)
      ≤ tensorLiouvilleDef_126 (CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => σ i • (A.res P).F x) N) (A.primeDef_126 P y) := hsum
    _ ≤ norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => σ i • (A.res P).F x) N) * norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) := (le_abs_self _).trans (abs_le_lem_606 _ _)
    _ ≤ norm_integral_eq_of_measurable_lem ((A.res P).F x) * √N * norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) := by
      rw [← combinatorics_graph_eq_zero_of_disjoint_abs_lem]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg)
    _ = norm_integral_eq_of_measurable_lem ((A.res P).F x) * norm_integral_eq_of_measurable_lem (A.primeDef_126 P y) * √N := by ring

theorem combinatorics_graph_eq_of_prime_lem_80 {A : MatrixLinearNs110} (P : Nat.Primes) {y z : A.M.F} (h0 : tensorLiouvilleDef_126 y z = 0)
    (h1 : tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) = 0) : A.primeDef_126 P (y ⊞₂ z) = A.primeDef_126 P y ⊞₂ A.primeDef_126 P z := by
  have hdist : dist (A.primeDef_126 P y) (A.primeDef_126 P z) = dist y z := by
    have h2 : dist (A.primeDef_126 P y) (A.primeDef_126 P z) ^ 2 = dist y z ^ 2 := by
      rw [abs_le_lem_16, abs_le_lem_16, MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact convex_measure_eq_lem_1658 (MatrixLinearNs110.convex_measure_le_lem_2554 P) (MatrixLinearNs110.convex_measure_eq_lem_6320 P) hdist

theorem combinatorics_graph_eq_zero_of_prime_disjoint_lem {A : MatrixLinearNs110} (P : Nat.Primes) {I I' : Finset CombinatoricsGraphNs16} {y : A.M.F} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hy : ConvexMeasureConeNs26 I y) (hc : y.integrable_integral_eq_of_tendsto_lem = 0) (hx : x.ConvexMeasureNs1992 I') (hxp : x.CombinatoricsGraphNs34) (hd : Disjoint I I') :
    tensorLiouvilleDef_126 (A.primeDef_126 P y) ((A.res P).F x) = 0 ∧ A.primeDef_126 P (y ⊞₂ A.F x) = A.primeDef_126 P y ⊞₂ (A.res P).F x := by
  have h0 : tensorLiouvilleDef_126 y (A.F x) = 0 := combinatorics_graph_eq_zero_of_disjoint_lem hy hx hxp hd
  have hip : tensorLiouvilleDef_126 (A.primeDef_126 P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [convex_measure_eq_lem_500]
      exact combinatorics_graph_le_of_prime_disjoint_lem P hy hx hxp hd
    · have := MatrixLinearNs110.convex_measure_le_lem_922 P y (A.F x)
      rwa [h0, MatrixLinearNs110.convex_measure_eq_lem_842 P hxp] at this
  refine ⟨hip, ?_⟩
  rw [combinatorics_graph_eq_of_prime_lem_80 P h0 (by rwa [MatrixLinearNs110.convex_measure_eq_lem_842 P hxp]), MatrixLinearNs110.convex_measure_eq_lem_842 P hxp]

theorem combinatorics_graph_eq_of_prime_lem_90 {A : MatrixLinearNs110} (P : Nat.Primes) {Γ Δ : Type} {X : towerBound → Γ} {W : towerBound → Δ} {y : A.M.F}
    (hy : ConvexMeasureConeNs2 X y) (hc : y.integrable_integral_eq_of_tendsto_lem = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.primeDef_126 P (y ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 W) = A.primeDef_126 P y ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 hind
  have h_step_hyp_32146 : Loc (convex_measure_eq_lem_1760 g W) := ⟨I', hW'⟩
  have hon : (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g W))).ConvexMeasureNs1992 I' := ConvexMeasureNs406.convex_measure_eq_lem_6660 (MatrixLinearNs370.convex_measure_iff_lem_274.1 hW')
  have h_step_hyp_15458 : (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g W))).CombinatoricsGraphNs34 := convex_measure_eq_lem_3392 h_step_hyp_32146
  have h_step_hyp_23722 : ConvexMeasureConeNs26 I (g • y) := by
    intro h I'' h_eq_hyp_9790 hdisj
    have h_step_hyp_1560 : convex_measure_eq_lem_1760 (g⁻¹ * h * g) X = X := by
      rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, ConvexMeasureNs182.witt_subspace_eq_lem_1874, MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj.symm hX,
        ConvexMeasureNs182.core_arithmetic_eq_lem_12090]
    have := hy (g⁻¹ * h * g) h_step_hyp_1560
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have h_eq_hyp_8354 : (g • y).integrable_integral_eq_of_tendsto_lem = 0 := by rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816, hc]
  obtain ⟨h0, -⟩ := combinatorics_graph_eq_zero_of_prime_disjoint_lem P h_step_hyp_23722 h_eq_hyp_8354 hon h_step_hyp_15458 hd
  have hq : tensorLiouvilleDef_126 (g • y) (A.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g W)))) = 0 := combinatorics_graph_eq_zero_of_disjoint_lem h_step_hyp_23722 hon h_step_hyp_15458 hd
  have key : A.primeDef_126 P (g • y ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 g W)) =
      A.primeDef_126 P (g • y) ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 (A.res P) (convex_measure_eq_lem_1760 g W) := by
    have h_step_hyp_26672 : A.primeDef_126 P (c • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (convex_measure_eq_lem_1760 g W)) = c • IsMvpolyPolyIdealEqZeroPred12 (A.res P) (convex_measure_eq_lem_1760 g W) := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, convex_measure_eq_lem_3152 P h_step_hyp_32146]
    rw [combinatorics_graph_eq_of_prime_lem_80 P ?_ ?_, h_step_hyp_26672]
    · simp only [IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_5064]
      rw [hq, mul_zero]
    · rw [h_step_hyp_26672]
      simp only [IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_5064]
      rw [h0, mul_zero]
  have h_step_hyp_16948 : ∀ {K : Type} [Field K] (V : ConvexMeasureNs210 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 V (convex_measure_eq_lem_1760 g W)) = u ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 V W := by
    intro K _ V u
    rw [← convex_measure_eq_lem_5350 g hW, ConvexMeasureNs210.convex_measure_eq_lem_14 V g⁻¹, ConvexMeasureNs210.convex_measure_eq_lem_4974, ConvexMeasureNs210.convex_measure_eq_lem_4068]
    simp only [← ConvexMeasureNs210.convex_measure_eq_lem_14, inv_smul_smul]
  rw [← h_step_hyp_16948 A.toConvexMeasureNs210 y, convex_measure_eq_lem_3732, key, convex_measure_eq_lem_3732, h_step_hyp_16948 (A.res P)]

end AnalyticZeroFree
