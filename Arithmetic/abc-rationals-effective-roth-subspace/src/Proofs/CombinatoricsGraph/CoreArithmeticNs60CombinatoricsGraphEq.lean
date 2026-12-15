import Proofs.CoreArithmetic.CoreArithmeticNs60DisjointExistsPred2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem combinatorics_graph_eq_of_cont_lem_2 {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : FilteredRingGrading.ConvexMeasureNs412 φ) (hc : Continuous φ) (x : FilteredRingGrading L) :
    FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (FilteredRingGrading.comp φ h x) = FilteredRingGrading.comp φ h (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) := by
  ext a
  rw [FilteredRingGrading.convex_measure_eq_lem_466]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_lt_lem_150 h _ h1, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_lt_lem_150 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_762 h _ h2,
      FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_762 h _ h2, FilteredRingGrading.convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_566 h _ hiff, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_566 h _ hiff]
  rfl

theorem combinatorics_graph_eq_lem_6332 (hV : IsCoreArithmeticEqPred3036) : IsPrimeZmodEqPred6 := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at h_le_hyp_15198
  obtain ⟨hs, hc⟩ := hM P hP h_le_hyp_15198.2
  have h_exp_le_hyp_114 := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_le_hyp_15198.1 _ h_exp_le_hyp_114⟩
  rw [hw P hP _ g h_exp_le_hyp_114.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem combinatorics_graph_eq_lem_1096 (hR : CoreArithmeticNs3958.IsCoreArithmeticEqPred1134) : IsCoreArithmeticEqPred1818 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.coreArithmeticDef_304 := by gcongr
  simp only [Finset.mem_union, not_or] at h_le_hyp_15198
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := h_le_hyp_15198
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).matrix_linear_eq_lem_120 g (u ⊞₂ u') = u ⊞₂ u'
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4974]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have artin_galois_eq_lem_2998 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') u u'
    have det_eq_lem_342 := dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (u ⊞₂ u')
    linarith

theorem combinatorics_graph_eq_lem_2986 : IsCoreArithmeticEqPred1422 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).matrix_linear_eq_lem_120 g (ξ • u) = ξ • u
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4068]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem combinatorics_graph_eq_lem_5918 : IsCoreArithmeticLePred108 := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨u, hu, ?_⟩
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
    simpa using (PlacedTensorLiouville.MatrixLinearNs110.convex_measure_le_lem_2554 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) u]

theorem combinatorics_graph_eq_lem_3334 : IsCoreArithmeticEqPred810 := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨FilteredRingGrading.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (combinatorics_graph_eq_of_cont_lem_2 ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).prop_fld_1460 g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (FilteredRingGrading.comp φ hφ) (hu g hg))
  · have h_step_hyp_26672 : A.primeDef_126 P (FilteredRingGrading.comp φ hφ y) = FilteredRingGrading.comp φ hφ (A.primeDef_126 P y) :=
      combinatorics_graph_eq_of_cont_lem_2 (A.red P (ι := Unit)) (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P) hφ hL.continuous y
    rw [h_step_hyp_26672]
    simpa using ((FilteredRingGrading.convex_measure_prop_lem_1816 hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end ExplicitBounds.CoreArithmeticNs60
