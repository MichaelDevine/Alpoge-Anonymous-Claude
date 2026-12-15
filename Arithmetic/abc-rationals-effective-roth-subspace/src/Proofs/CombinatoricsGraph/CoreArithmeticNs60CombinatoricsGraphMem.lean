import Proofs.CoreArithmetic.CoreArithmeticNs60CoreArithmetic2444
import Proofs.CoreArithmetic.CoreArithmeticNs60CoreArithmeticCopy
import Proofs.CoreArithmetic.CoreArithmeticNs178CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMove
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem combinatorics_graph_mem_lem_304 {ι : Type} (W : Finset ι) (q : ι → Finset CombinatoricsGraphNs16 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CombinatoricsGraphNs16, ∀ i ∈ W, q i N := by
  classical
  choose! J matrix_eq_zero_lem_168 using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (matrix_eq_zero_lem_168 i hi)⟩

private theorem sqrt_le_lem_124 {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem combinatorics_graph_eq_lem_6042 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (y : A.M.F) :
    norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ^ 2 = 4 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 - dist y (g • y) ^ 2 := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g y
  have h_eq_hyp_8354 : (g • y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := ConvexMeasureNs210.convex_measure_eq_lem_6816 A.toConvexMeasureNs210 g y
  have prod_prop_lem := CoreArithmeticNs3666.convex_measure_le_lem_3988 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254
  have hdist := CoreArithmeticNs3666.abs_le_lem_16 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254
  have h_mem_hyp_3636 : dist y (g • y) ^ 2 = dist y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254 ^ 2 := by
    rw [FilteredRingGrading.convex_measure_le_lem_2794 h_sum_hyp_258 y (g • y), h_eq_hyp_8354]
    ring
  rw [← ExplicitBounds.CoreArithmeticNs178.core_arithmetic_eq_lem_8996]
  rw [h_step_hyp_16176] at prod_prop_lem hdist
  linarith

theorem combinatorics_graph_eq_lem_4204 (hR : CoreArithmeticNs3958.IsCoreArithmeticEqPred1134) : IsSqrtCardExistsPred := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, h_step_hyp_63096, -⟩ := hR
  intro A d n S I y e m h_le_hyp_4390 ⟨B₁, hB₁, h_step_hyp_47996⟩ he h_card_lt_hyp
  have h_step_hyp_50422 : ∀ g : SchemesCurvesNs400, S.ArtinGaloisNs2078 (g • y) := fun g => by
    obtain ⟨cardDef_78, hInt, hD⟩ := h_le_hyp_4390
    obtain ⟨h₁, h₂, h₃⟩ := h_step_hyp_63096 d y S.core_arithmetic_le_lem_1038 g cardDef_78 hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have matrix_linear_mem_lem_1702 : 0 ≤ S.coreArithmeticDef_2036 := Real.sqrt_nonneg _
  have h_step_hyp_26672 (P : Nat.Primes) (k : SchemesCurvesNs400) : A.primeDef_126 P (k • y) = k • A.primeDef_126 P y := A.convex_measure_eq_lem_7158 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.coreArithmeticDef_304) :
      ((B ∪ B').card : ℝ) ≤ m + S.coreArithmeticDef_304 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := combinatorics_graph_mem_lem_304 S.IsDisjointAbsPrimeEventuallyPred (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : towerBound → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) ∧
        Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧ (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e)
    (fun P J J' matrix_eq_zero_lem_168 hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right matrix_eq_zero_lem_168)), hw⟩)
    (fun P hP => by
      by_cases h_le_hyp_15198 : P ∈ B₁
      · exact ⟨∅, fun h => (h h_le_hyp_15198).elim⟩
      obtain ⟨Γ, E, w, h_step_hyp_26658, hfix, hdist⟩ := h_step_hyp_47996 P hP h_le_hyp_15198
      obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_step_hyp_26658.1
      exact ⟨J, fun _ => ⟨Γ, E, w, matrix_eq_zero_lem_168.mono (Finset.coe_subset.2 Finset.subset_union_right), h_step_hyp_26658,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', h_step_hyp_10822⟩ := MatrixLinearNs370.disjoint_exists_lem_6 K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have h_disjoint_hyp_6 : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have h_le_hyp_15262 {Γ : Type} {E : towerBound → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16))
      (h_step_hyp_26658 : Indep E (MatrixLinearNs370.IsPrimeLePred116 I)) :=
    disjoint_eq_lem_6 E I K K' g h_disjoint_hyp_6 hKK' (by rwa [hIK]) h_step_hyp_10822 h_step_hyp_26658
  obtain ⟨g', N', hNN', h_norm_le_hyp_172, matrix_linear_mem_of_ideal_lem_42⟩ := core_arithmetic_eq_lem_13032 y h_le_hyp_4390.1 (I ∪ N₀)
  obtain ⟨B₃, h_not_hyp_12, h₃⟩ := hT S y (g' • y) h_le_hyp_4390 (h_step_hyp_50422 g')
  obtain ⟨P, h_step_hyp_48220, h_le_hyp_15198⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.IsDisjointAbsPrimeEventuallyPred) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.IsDisjointAbsPrimeEventuallyPred.card := by
      linarith [hcard B₁ B₃ hB₁ h_not_hyp_12, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans h_not_hyp_12]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at h_le_hyp_15198
  obtain ⟨Γ, E, w, h_le_hyp_8370, h_step_hyp_26658, hfix, hdist⟩ := hN₀ P h_step_hyp_48220 h_le_hyp_15198.1
  obtain ⟨-, -, h_step_hyp_44464, -⟩ := h₃ P h_step_hyp_48220 h_le_hyp_15198.2
  rw [h_step_hyp_26672 P g'] at h_step_hyp_44464
  have heq := core_arithmetic_eq_lem_5278 E w g g' hfix (h_le_hyp_15262 h_le_hyp_8370 h_step_hyp_26658).1
    (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (matrix_linear_mem_of_ideal_lem_42 E h_le_hyp_8370) h_le_hyp_8370 hNN'.symm)
  have hlip : dist (A.primeDef_126 P y) (g • A.primeDef_126 P y) ≤ dist y (g • y) := by
    simpa [h_step_hyp_26672] using (A.convex_measure_le_lem_2554 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.primeDef_126 P y) (g • A.primeDef_126 P y) (g • w)
  have a₂ := dist_triangle4 (A.primeDef_126 P y) w (g' • w) (g' • A.primeDef_126 P y)
  have b₁ := dist_smul g (A.primeDef_126 P y) w
  have b₂ := dist_smul g' w (A.primeDef_126 P y)
  have b₃ := dist_comm w (A.primeDef_126 P y)
  have h_step_hyp_61312 : Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg (Real.sqrt_nonneg _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [h_norm_le_hyp_172, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (4 * e + S.coreArithmeticDef_2036) :=
    sqrt_le_lem_124 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by linarith)
      (combinatorics_graph_eq_lem_6042 g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) h_le_hyp_4390 (h_step_hyp_50422 g)
  refine ⟨g, ⟨K ∪ K', h_disjoint_hyp_6, (MatrixLinearNs370.CombinatoricsGraphNs702.renaming h_step_hyp_10822).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ h_step_hyp_18422 => ?_⟩
  rw [Finset.mem_union, not_or] at h_step_hyp_18422
  obtain ⟨Γ, E, w, h_le_hyp_8370, h_step_hyp_26658, hfix, hdist⟩ := hN₀ Q hQ h_step_hyp_18422.1
  obtain ⟨-, prod_prop_lem, -, -⟩ := h₂ Q hQ h_step_hyp_18422.2
  rw [h_step_hyp_26672 Q g] at prod_prop_lem
  refine ⟨Γ × Γ, MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E, w ⊞₂ g • w, (h_le_hyp_15262 h_le_hyp_8370 h_step_hyp_26658).2, fun h hh => ?_, ?_⟩
  · have h_le_hyp_1368 : convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g E) = convex_measure_eq_lem_1760 g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have h_step_hyp_46626 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g E)) = E
        rw [h_le_hyp_1368]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (ConvexMeasureNs210.convex_measure_eq_lem_4974 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw h_step_hyp_46626)
  · have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 Q y) (g • A.primeDef_126 Q y) w (g • w)
    have := dist_smul g (A.primeDef_126 Q y) w
    linarith [dist_triangle (A.primeDef_126 Q (y ⊞₂ g • y)) (A.primeDef_126 Q y ⊞₂ g • A.primeDef_126 Q y) (w ⊞₂ g • w)]

end ExplicitBounds.CoreArithmeticNs60
