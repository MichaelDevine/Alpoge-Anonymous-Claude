import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.ConvexMeasureIndexNs Arithmetic2.E

theorem convex_measure_eq_lem_1702 : ConvexMeasureStruct102 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := PlacedTensorLiouville.Heights.ConvexMeasureIndexNs.zmod_exists_lem_42 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem convex_measure_eq_lem_3306 : DisjointZmodStruct2 := by
  intro σ _ _ q _ Z I K π IsConvexMeasureExistsPred82 hR
  obtain ⟨E₀, J, hd, h_step_hyp_40588, matrix_eq_zero_lem_168⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 (σ → ZMod q) (I ∪ K)
  have h_step_hyp_5706 : DependsOn E₀ ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.card_eq_lem_652 matrix_eq_zero_lem_168).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (IsConvexMeasureExistsPred82 α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, IsConvexMeasureExistsPred82 α⟩
  have primeDef_224 : Loc fun ω α => Z α ω % (q : ℤ) := (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_hyp_40588.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := PlacedTensorLiouville.MatrixLinearNs370.combinatorics_graph_ne_lem_72 h_step_hyp_5706 hZc
    (ε := absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => IsConvexMeasureLePred120 q)) fun A => by
      rw [← convex_measure_eq_of_zmod_lem_424 h_step_hyp_40588, convex_measure_eq_zero_lem_282]
      have h := (abs_sub_le_iff.1 (abs_le_lem_1066 (CoreArithmeticInjNs2.map fun ω α => ((E₀ ω α).val : ℤ))
        (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_eq_lem_70 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_eq_lem_70 primeDef_224) MeasurableSet.of_discrete] at h
      simpa [card_abs_prod_le_lem] using h
  have core_arithmetic_eq_lem_15176 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_880 hg h_step_hyp_5706
  refine ⟨fun α ω => convex_measure_eq_lem_1760 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (core_arithmetic_eq_lem_15176 fun i hi => e i (by simpa using hi)) α,
    h_step_hyp_40588.convex_measure_eq_lem_1760 g, (convex_measure_iff_lem_124 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end Arithmetic2.E.ConvexMeasureNs106
