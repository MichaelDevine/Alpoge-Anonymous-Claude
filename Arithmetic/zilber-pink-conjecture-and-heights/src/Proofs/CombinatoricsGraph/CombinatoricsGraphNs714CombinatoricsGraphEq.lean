import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs714
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem combinatorics_graph_eq_lem_2340 (hT : HeightTransfer) : CombinatoricsGraphNs714 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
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
    have t := (hc P hP h_eq_hyp_1636).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have artin_galois_eq_lem_2998 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') (w P E) (w' P E)
    have det_eq_lem_342 := dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (w P E ⊞₂ w' P E)
    linarith

theorem combinatorics_graph_eq_lem_88 (hT : HeightTransfer) : IsCardAbsExistsPred8 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, h_le_hyp_15198⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => coeff_ne_zero_of_val_lem P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at h_le_hyp_15198
  obtain ⟨⟨⟨hP1, hP2⟩, h_eq_hyp_1636⟩, h_step_hyp_23492⟩ := h_le_hyp_15198
  obtain ⟨E, hE⟩ := hf P hP h_eq_hyp_1636
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP h_step_hyp_23492).2.2.1
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (PlacedTensorLiouville.MatrixLinearNs110.convex_measure_le_lem_2554 (A := A) P).dist_le_mul y y'
  have polynomial_rings_mem_of_separable_val_lem : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have artin_galois_mem_lem_968 := dist_triangle4 (w P E) (A.primeDef_126 P y) (A.primeDef_126 P y') (w' P E)
  have core_arithmetic_eq_zero_of_det_lem := dist_triangle4 (A.primeDef_126 P y) (w P E) (w' P E) (A.primeDef_126 P y')
  rw [dist_comm (w P E) (A.primeDef_126 P y)] at artin_galois_mem_lem_968
  rw [dist_comm (w' P E) (A.primeDef_126 P y')] at core_arithmetic_eq_zero_of_det_lem
  rw [abs_le]
  constructor <;> linarith

theorem combinatorics_graph_eq_lem_6368 : IsCoreArithmeticEqPred400 := fun _ _ hT => combinatorics_graph_eq_lem_2340 hT

theorem combinatorics_graph_eq_lem_474 : IsCoreArithmeticEqPred1590 := fun _ _ hT => combinatorics_graph_eq_lem_88 hT

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs714
