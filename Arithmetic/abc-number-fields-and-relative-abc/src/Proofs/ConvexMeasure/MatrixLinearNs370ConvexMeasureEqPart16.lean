module

public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEq

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104
theorem convex_measure_eq_lem_3052 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) = ComplexAnalyticNs196.card_abs_prod_le_lem fun x : ConvexMeasureStruct130 I => P (Z (extend_2 I x)) :=
  abs_eq_lem_698 (convex_measure_prop_lem_664 h (convex_measure_exists_lem_434 Z P))

theorem convex_measure_eq_lem_3884 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    H Z = ComplexAnalyticNs196.H fun x : ConvexMeasureStruct130 I => Z (extend_2 I x) := by
  classical
  rw [H, ComplexAnalyticNs196.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : ConvexMeasureStruct130 I => Z (extend_2 I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (convex_measure_eq_lem_3052 h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (convex_measure_eq_zero_lem_50 fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨IsPrimeLePred116 I ω, Finset.mem_univ _, (convex_measure_eq_lem_7540 h ω).trans e⟩

theorem convex_measure_prop_lem_520 {Z : towerBound → Γ} {Z' : towerBound → Δ} {S : Set CombinatoricsGraphNs16} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (mvpoly_poly_eq_lem_28 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end CombinatoricsGraphNs104

theorem convex_measure_le_lem_2870 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) : H Z = artinGaloisDef_934 I (Setoid.ker Z) := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 h, combinatorics_graph_eq_lem_270]
  exact ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun _ _ => Quotient.eq
theorem log_le_lem_1278 (Z : towerBound → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _) (CombinatoricsGraphNs104.convex_measure_le_lem_142 _)
theorem MatrixLinearNs1134.H [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI]
  exact ComplexAnalyticNs196.log_card_eq_lem_12 fun c => (CombinatoricsGraphNs104.convex_measure_eq_lem_3052 hI (· = c)).symm.trans (h.2 c)
theorem log_card_sum_le_lem_82 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI, CombinatoricsGraphNs104.convex_measure_eq_lem_3884 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 hI h')]
  exact ComplexAnalyticNs196.convex_measure_iff_lem_152 fun _ _ => h' _ _
theorem convex_measure_le_lem_106 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') : H (mvpoly_poly_eq_lem_28 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 h h'
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI, CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI', CombinatoricsGraphNs104.convex_measure_eq_lem_3884 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI')]
  exact ComplexAnalyticNs196.convex_measure_le_lem_106 _ _
theorem Indep.H {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : H (mvpoly_poly_eq_lem_28 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 h.1 h.2.1
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI, CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI', CombinatoricsGraphNs104.convex_measure_eq_lem_3884 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI')]
  refine ComplexAnalyticNs196.convex_measure_eq_lem_5490 fun a b => ?_
  rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_3052 hI (· = a), ← CombinatoricsGraphNs104.convex_measure_eq_lem_3052 hI' (· = b), ← h.2.2]
  exact (CombinatoricsGraphNs104.convex_measure_eq_lem_3052 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem log_ne_of_ncard_lem {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (mvpoly_poly_eq_lem_28 Z Z') - H Z' ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω) + (card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 h h'
  have coreArithmeticDef_620 := ComplexAnalyticNs196.log_card_ne_lem_4 (fun x : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => Z (extend_2 I x)) (fun x => Z' (extend_2 I x)) id h.convex_measure_eq_lem_52.toFinset
    fun x => by simp
  have log : Real.log h.convex_measure_eq_lem_52.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.convex_measure_eq_lem_52 ▸ hN))
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI', CombinatoricsGraphNs104.convex_measure_eq_lem_3884 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI'),
    CombinatoricsGraphNs104.convex_measure_eq_lem_3052 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hI hI') fun x => x.1 ≠ x.2]
  exact coreArithmeticDef_620.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ComplexAnalyticNs196.convex_measure_le_lem_3616 _)))
theorem log_card_ne_lem_2 [Fintype Γ] {Z : towerBound → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Z ω ≠ c₀) +
    (card_abs_prod_le_lem fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have coreArithmeticDef_620 := ComplexAnalyticNs196.coreArithmeticDef_620 (fun x : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => Z (extend_2 I x)) (fun _ => ()) fun _ => c₀
  have unit : ComplexAnalyticNs196.H (fun _ : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => ()) ≤ 0 := by simpa using ComplexAnalyticNs196.log_card_sum_le_lem_20 fun _ : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => ()
  have mono : ComplexAnalyticNs196.H (fun x : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => Z (extend_2 I x)) ≤ ComplexAnalyticNs196.H fun x : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => (Z (extend_2 I x), ()) :=
    ComplexAnalyticNs196.convex_measure_iff_lem_152 fun _ _ => congrArg Prod.fst
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI, CombinatoricsGraphNs104.convex_measure_eq_lem_3052 hI (· ≠ c₀)]
  rw [ComplexAnalyticNs196.IsConvexMeasureLePred86] at coreArithmeticDef_620
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
