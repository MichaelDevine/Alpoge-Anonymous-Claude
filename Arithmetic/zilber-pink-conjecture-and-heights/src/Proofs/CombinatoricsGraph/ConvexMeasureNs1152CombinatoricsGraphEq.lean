import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1152
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs48

theorem combinatorics_graph_eq_of_cont_lem_2 {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : FilteredRingGrading.ConvexMeasureNs412 φ) (hc : Continuous φ) (x : FilteredRingGrading L) :
    FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (FilteredRingGrading.comp φ h x) = FilteredRingGrading.comp φ h (FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) := by
  ext a
  rw [FilteredRingGrading.convex_measure_eq_lem_466]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_lt_lem_150 h _ h1, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_lt_lem_150 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_762 h _ h2, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_762 h _ h2,
      FilteredRingGrading.convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
  push_neg at h1 h2
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := h1
  obtain ⟨mvpoly_poly_eq_lem_1986, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨matrix_linear_eq_lem_4104, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 polynomial_rings_eq_lem_496)⟩
  have coeff_ne_zero_of_val_lem : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨mvpoly_poly_eq_lem_1986, hb1⟩
  have polynomial_rings_eq_lem_148 : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := polynomial_rings_eq_lem_148.csInf_mem coeff_ne_zero_of_val_lem hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_566 h _ hiff, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_le_lem_566 h _ hiff]
  all_goals exact rfl

theorem combinatorics_graph_eq_lem_5508 : IsCoreArithmeticEqPred1184 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_le_hyp_15198
    obtain ⟨hs, hc⟩ := hM P hP h_le_hyp_15198.2
    have h_exp_le_hyp_114 := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h_le_hyp_15198.1 _ h_exp_le_hyp_114⟩
    rw [hw P hP _ g h_exp_le_hyp_114.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem combinatorics_graph_eq_lem_6080 : IsCoreArithmeticEqPred1594 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_le_hyp_15198 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at h_le_hyp_15198
    obtain ⟨⟨hP1, hP2⟩, h_eq_hyp_1636⟩ := h_le_hyp_15198
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).matrix_linear_eq_lem_120 g (u ⊞₂ u') = u ⊞₂ u'
      rw [ConvexMeasureNs210.convex_measure_eq_lem_4974]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP h_eq_hyp_1636).2.1
      have artin_galois_eq_lem_2998 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') u u'
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (u ⊞₂ u')
      linarith

theorem combinatorics_graph_eq_lem_3214 : IsCoreArithmeticEqPred2266 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).matrix_linear_eq_lem_120 g (ξ • u) = ξ • u
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4068]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem combinatorics_graph_eq_lem_1200 : IsCoreArithmeticEqPred2340 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨u, hu, ?_⟩
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
    simpa using (PlacedTensorLiouville.MatrixLinearNs110.convex_measure_le_lem_2554 (A := A) P).dist_le_mul y' y
  have det_eq_lem_342 := dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) u
  linarith

theorem combinatorics_graph_eq_lem_6234 : IsCoreArithmeticEqPred1222 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP h_le_hyp_15198 E hE
  refine ⟨FilteredRingGrading.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := combinatorics_graph_eq_of_cont_lem_2 (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).prop_fld_1460 g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (FilteredRingGrading.comp φ hφ) (hu g hg))
  · have e1 : A.primeDef_126 P (FilteredRingGrading.comp φ hφ y) = FilteredRingGrading.comp φ hφ (A.primeDef_126 P y) :=
      combinatorics_graph_eq_of_cont_lem_2 (A.red P (ι := Unit)) (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P) hφ hL.continuous y
    rw [e1]
    refine ((FilteredRingGrading.convex_measure_prop_lem_1816 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1152
