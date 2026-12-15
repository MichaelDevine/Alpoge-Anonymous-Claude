module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_7084 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) (g : convexMeasureDef_312) (y : w.W.M.F) :
    w.primeDef_126 p (g • y) = g • w.primeDef_126 p y := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14 w.W, ConvexMeasureNs210.convex_measure_eq_lem_14 (w.A.res p.1.P)]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_7158 w.toConvexMeasureReductionNs p g y

theorem artin_galois_eq_zero_of_disjoint_lem (w : CombinatoricsGraphNs232 L) {I I' : Finset CombinatoricsGraphNs16} {y : w.W.M.F} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hy : ConvexMeasureConeNs26 I y) (hx : x.ConvexMeasureNs1992 I') (hxp : x.CombinatoricsGraphNs34) (hd : Disjoint I I') : tensorLiouvilleDef_126 y (w.W.F x) = 0 := by
  haveI := w.toExt.artin_galois_eq_lem_1964
  rw [convex_measure_eq_lem_500]
  exact convex_measure_eq_zero_of_disjoint_lem_2 (W := w.W) hd.symm (convex_measure_eq_lem_858 hxp) (disjoint_exists_lem_46 hx) hy

theorem artin_galois_le_of_disjoint_lem_4 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {I I' : Finset CombinatoricsGraphNs16} {y : w.W.M.F} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hy : ConvexMeasureConeNs26 I y) (hx : x.ConvexMeasureNs1992 I') (hxp : x.CombinatoricsGraphNs34) (hd : Disjoint I I') :
    tensorLiouvilleDef_126 ((w.A.res p.1.P).F x) (w.primeDef_126 p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := disjoint_exists_lem_14 hd ∅
  have hfix : ∀ i, σ i • w.primeDef_126 p y = w.primeDef_126 p y := by
    intro i
    rw [← artin_galois_eq_lem_7084 w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (CombinatoricsGraphNs702.renaming (hc.convex_measure_eq_lem_6174 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.core_arithmetic_eq_lem_5888 i)).symm
  have hip : ∀ i, tensorLiouvilleDef_126 (σ i • (w.A.res p.1.P).F x) (w.primeDef_126 p y) = tensorLiouvilleDef_126 ((w.A.res p.1.P).F x) (w.primeDef_126 p y) := by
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
  refine convex_measure_le_lem_3998 (D := norm_integral_eq_of_measurable_lem ((w.A.res p.1.P).F x) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p y)) fun N hN => ?_
  have hsum := sum_le_lem_1212 (fun i => σ i • (w.A.res p.1.P).F x) N (w.primeDef_126 p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [abs_eq_lem_1392] at hsum
  have hn := convex_measure_le_lem_514 (X := (w.A.res p.1.P).M.F) hc' (convex_measure_eq_lem_858 (W := w.A.res p.1.P) hxp)
    (disjoint_exists_lem_46 (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * tensorLiouvilleDef_126 ((w.A.res p.1.P).F x) (w.primeDef_126 p y)
      ≤ tensorLiouvilleDef_126 (CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => σ i • (w.A.res p.1.P).F x) N) (w.primeDef_126 p y) := hsum
    _ ≤ norm_integral_eq_of_measurable_lem (CoreArithmeticNs3666.abs_eq_zero_lem_246 (fun i => σ i • (w.A.res p.1.P).F x) N) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p y) :=
        (le_abs_self _).trans (abs_le_lem_606 _ _)
    _ ≤ norm_integral_eq_of_measurable_lem ((w.A.res p.1.P).F x) * √N * norm_integral_eq_of_measurable_lem (w.primeDef_126 p y) := by
      rw [← combinatorics_graph_eq_zero_of_disjoint_abs_lem]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg)
    _ = norm_integral_eq_of_measurable_lem ((w.A.res p.1.P).F x) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p y) * √N := by ring

theorem artin_galois_eq_lem_5548 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {y z : w.W.M.F} (h0 : tensorLiouvilleDef_126 y z = 0)
    (h1 : tensorLiouvilleDef_126 (w.primeDef_126 p y) (w.primeDef_126 p z) = 0) : w.primeDef_126 p (y ⊞₂ z) = w.primeDef_126 p y ⊞₂ w.primeDef_126 p z := by
  have hdist : dist (w.primeDef_126 p y) (w.primeDef_126 p z) = dist y z := by
    have h2 : dist (w.primeDef_126 p y) (w.primeDef_126 p z) ^ 2 = dist y z ^ 2 := by
      rw [abs_le_lem_16, abs_le_lem_16, (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p y).2, (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.primeDef_126 p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs p a b
  exact convex_measure_eq_lem_1658 hlip (fun a u => (w.res p).convex_measure_eq_lem_6320 a u) hdist

theorem combinatorics_graph_eq_of_prime_lem_90 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {Γ Δ : Type} {zmodDef_102 : towerBound → Γ} {Z : towerBound → Δ} {y : w.W.M.F}
    (hy : MatrixLinearNs370.ConvexMeasureConeNs2 zmodDef_102 y) (hc : y.integrable_integral_eq_of_tendsto_lem = 0) (hind : Indep zmodDef_102 Z) (IsConvexMeasureExistsPred82 : Loc Z) :
    w.primeDef_126 p (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) = w.primeDef_126 p y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 hind
  have h_step_hyp_32146 : Loc (convex_measure_eq_lem_1760 g Z) := ⟨I', hW'⟩
  have hon : (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g Z))).ConvexMeasureNs1992 I' := ConvexMeasureNs406.convex_measure_eq_lem_6660 (MatrixLinearNs370.convex_measure_iff_lem_274.1 hW')
  have h_step_hyp_15458 : (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g Z))).CombinatoricsGraphNs34 := convex_measure_eq_lem_3392 h_step_hyp_32146
  have h_step_hyp_23722 : ConvexMeasureConeNs26 I (g • y) := by
    intro h I'' h_eq_hyp_9790 hdisj
    have h_step_hyp_1560 : convex_measure_eq_lem_1760 (g⁻¹ * h * g) zmodDef_102 = zmodDef_102 := by
      rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, ConvexMeasureNs182.witt_subspace_eq_lem_1874, MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj.symm hX,
        ConvexMeasureNs182.core_arithmetic_eq_lem_12090]
    have := hy (g⁻¹ * h * g) h_step_hyp_1560
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : tensorLiouvilleDef_126 (g • y) (w.W.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g Z)))) = 0 := artin_galois_eq_zero_of_disjoint_lem w h_step_hyp_23722 hon h_step_hyp_15458 hd
  have h0 : tensorLiouvilleDef_126 (w.primeDef_126 p (g • y)) ((w.A.res p.1.P).F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [convex_measure_eq_lem_500]
      exact artin_galois_le_of_disjoint_lem_4 w p h_step_hyp_23722 hon h_step_hyp_15458 hd
    · have := (w.res p).convex_measure_le_lem_922 (g • y) (w.W.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g Z))))
      change tensorLiouvilleDef_126 _ _ ≤ tensorLiouvilleDef_126 (w.primeDef_126 p _) (w.primeDef_126 p _) at this
      rwa [hq, ConvexMeasureReductionNs.witt_subspace_eq_of_prime_lem_82 w.toConvexMeasureReductionNs p _ h_step_hyp_15458] at this
  have h_step_hyp_26672 : w.primeDef_126 p (IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 g Z)) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (convex_measure_eq_lem_1760 g Z) := convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p h_step_hyp_32146
  have key : w.primeDef_126 p (g • y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (convex_measure_eq_lem_1760 g Z)) = w.primeDef_126 p (g • y) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (convex_measure_eq_lem_1760 g Z) := by
    rw [artin_galois_eq_lem_5548 w p ?_ ?_, h_step_hyp_26672]
    · simpa only [IsMvpolyPolyIdealEqZeroPred12] using hq
    · rw [h_step_hyp_26672]
      simpa only [IsMvpolyPolyIdealEqZeroPred12] using h0
  have h_step_hyp_16948 : ∀ {K : Type} [Field K] (V : ConvexMeasureNs210 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ IsMvpolyPolyIdealEqZeroPred12 V (convex_measure_eq_lem_1760 g Z)) = u ⊞₂ IsMvpolyPolyIdealEqZeroPred12 V Z := by
    intro K _ V u
    rw [← convex_measure_eq_lem_5350 g IsConvexMeasureExistsPred82, ConvexMeasureNs210.convex_measure_eq_lem_14 V g⁻¹, ConvexMeasureNs210.convex_measure_eq_lem_4974]
    simp only [← ConvexMeasureNs210.convex_measure_eq_lem_14, inv_smul_smul]
  rw [← h_step_hyp_16948 w.W y, artin_galois_eq_lem_7084 w p, key, artin_galois_eq_lem_7084 w p, h_step_hyp_16948 (w.A.res p.1.P)]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
