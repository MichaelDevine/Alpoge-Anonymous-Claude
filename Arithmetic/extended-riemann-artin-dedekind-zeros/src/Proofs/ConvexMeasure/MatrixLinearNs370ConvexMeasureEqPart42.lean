module

public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104

theorem convex_measure_eq_lem_3052 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (P : Γ → Prop) : card_abs_prod_le_lem (fun ω => P (Z ω)) = ComplexAnalyticNs196.card_abs_prod_le_lem fun x : ConvexMeasureStruct130 I => P (Z (extend_2 I x)) :=
  abs_eq_lem_698 fun _ _ hxy ↦ by simp only [h hxy]

theorem convex_measure_eq_lem_3884 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    H Z = ComplexAnalyticNs196.H fun x : ConvexMeasureStruct130 I => Z (extend_2 I x) := by
  classical
  unfold H ComplexAnalyticNs196.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (convex_measure_eq_lem_3052 h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [ComplexAnalyticNs196.card_abs_prod_le_lem])

theorem convex_measure_prop_lem_520 {Z : towerBound → Γ} {Z' : towerBound → Δ} {S : Set CombinatoricsGraphNs16} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (mvpoly_poly_eq_lem_28 Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end CombinatoricsGraphNs104

open CombinatoricsGraphNs104

theorem convex_measure_le_lem_2870 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    H Z = artinGaloisDef_934 I (Setoid.ker Z) := by
  rw [convex_measure_eq_lem_3884 h, combinatorics_graph_eq_lem_270]
  exact ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun _ _ ↦ Quotient.eq

theorem log_le_lem_1278 (Z : towerBound → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (convex_measure_le_lem_3616 _) (convex_measure_le_lem_142 _)

theorem MatrixLinearNs1134.H [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [convex_measure_eq_lem_3884 hI]
  exact ComplexAnalyticNs196.log_card_eq_lem_12 fun a ↦ (convex_measure_eq_lem_3052 hI (· = a)).symm.trans (hu a)

theorem log_card_sum_le_lem_82 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [convex_measure_eq_lem_3884 hI, convex_measure_eq_lem_3884 fun x y hxy ↦ h' x y (hI hxy)]
  exact ComplexAnalyticNs196.convex_measure_iff_lem_152 fun _ _ hxy ↦ h' _ _ hxy

private theorem convex_measure_prop_lem_382 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset CombinatoricsGraphNs16, DependsOn Z (K : Set CombinatoricsGraphNs16) ∧ DependsOn Z' (K : Set CombinatoricsGraphNs16) :=
  let ⟨I, hI⟩ := IsConvexMeasureExistsPred82; let ⟨J, matrix_eq_zero_lem_168⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), matrix_eq_zero_lem_168.mono (by simp)⟩

theorem convex_measure_le_lem_106 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    H (mvpoly_poly_eq_lem_28 Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := convex_measure_prop_lem_382 h h'
  rw [convex_measure_eq_lem_3884 (convex_measure_prop_lem_520 hK hK'), convex_measure_eq_lem_3884 hK, convex_measure_eq_lem_3884 hK']
  exact ComplexAnalyticNs196.convex_measure_le_lem_106 _ _

theorem Indep.H {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : H (mvpoly_poly_eq_lem_28 Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := convex_measure_prop_lem_382 h.1 h.2.1
  have hP := convex_measure_prop_lem_520 hK hK'
  rw [convex_measure_eq_lem_3884 hP, convex_measure_eq_lem_3884 hK, convex_measure_eq_lem_3884 hK']
  refine ComplexAnalyticNs196.convex_measure_eq_lem_5490 fun a b => ?_
  rw [← convex_measure_eq_lem_3052 hK (· = a), ← convex_measure_eq_lem_3052 hK' (· = b), ← h.2.2 a b]
  exact (convex_measure_eq_lem_3052 hP fun p => p.1 = a ∧ p.2 = b).symm

theorem log_ne_of_ncard_lem {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (mvpoly_poly_eq_lem_28 Z Z') - H Z' ≤
      Real.binEntropy (card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω) + (card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := convex_measure_prop_lem_382 h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (extend_2 K x)
  have hR : Set.range (fun x => Z (extend_2 K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨IsPrimeLePred116 K ω, convex_measure_eq_lem_7540 hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have diff_on_diff_exists_lem_8 : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := ComplexAnalyticNs196.log_card_ne_lem_4 (fun x => Z (extend_2 K x)) (fun x => Z' (extend_2 K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := convex_measure_prop_lem_520 hK hK'
  simp only [ComplexAnalyticNs196.IsConvexMeasureLePred86, id] at hF
  rw [convex_measure_eq_lem_3884 hP, convex_measure_eq_lem_3884 hK', convex_measure_eq_lem_3052 hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8
    (ComplexAnalyticNs196.convex_measure_le_lem_3616 fun x => Z (extend_2 K x) ≠ Z' (extend_2 K x))]

theorem log_card_ne_lem_2 [Fintype Γ] {Z : towerBound → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Z ω ≠ c₀) +
      (card_abs_prod_le_lem fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := ComplexAnalyticNs196.coreArithmeticDef_620 (fun x => Z (extend_2 K x)) (fun _ => ()) fun _ => c₀
  have h0 := ComplexAnalyticNs196.log_card_sum_le_lem_20 fun _ : ConvexMeasureStruct130 K => ()
  simp [ComplexAnalyticNs196.IsConvexMeasureLePred86] at hF h0
  rw [convex_measure_eq_lem_3884 hK, convex_measure_eq_lem_3052 hK fun c => c ≠ c₀]
  linarith [ComplexAnalyticNs196.convex_measure_iff_lem_152 (Y := fun x => Z (extend_2 K x)) (Z := fun x => (Z (extend_2 K x), ()))
    fun _ _ => congrArg Prod.fst]

end PlacedTensorLiouville.MatrixLinearNs370
