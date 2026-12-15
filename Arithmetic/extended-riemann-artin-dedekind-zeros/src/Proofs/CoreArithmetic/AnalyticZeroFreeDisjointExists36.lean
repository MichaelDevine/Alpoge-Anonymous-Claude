module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem disjoint_exists_lem_36 {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset CombinatoricsGraphNs16) (V : Finset CombinatoricsGraphNs16) :
    ∃ (g : σ → convexMeasureDef_312) (J : σ → Finset CombinatoricsGraphNs16), (∀ i ∈ s, CombinatoricsGraphNs702 (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, h_step_hyp_36114, matrix_eq_zero_lem_168⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := disjoint_exists_lem_6 (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact h_step_hyp_36114 i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases h_ne_hyp_46 : j = a
      · exact absurd (hia.trans h_ne_hyp_46.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_ne_hyp_46
        simp only [Function.update_self, Function.update_of_ne h_ne_hyp_46]
        exact key j hj'
      · subst h_ne_hyp_46
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_ne_hyp_46
        simp only [Function.update_of_ne hia, Function.update_of_ne h_ne_hyp_46]
        exact matrix_eq_zero_lem_168 i hi' j hj' hij

end AnalyticZeroFree
