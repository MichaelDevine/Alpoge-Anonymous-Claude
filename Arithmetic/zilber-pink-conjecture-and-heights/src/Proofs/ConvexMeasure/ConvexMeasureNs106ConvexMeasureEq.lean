import Proofs.ConvexMeasure.EConvexMeasureStruct124
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

open Classical in
theorem convex_measure_eq_lem_654 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : towerBound → ∀ β, ConvexMeasurePiNs.box (w β)}
    (hE : PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => expDef_50 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_eq_lem_70 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ConvexMeasurePiNs.card_mem_lem_52]
  by_cases hx : ∀ β, x β ∈ ConvexMeasurePiNs.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : CoreArithmeticInjNs2.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem convex_measure_eq_lem_940 : DisjointStruct6 := by
  intro τ _ I w
  have : Nonempty (∀ β, ConvexMeasurePiNs.box (w β)) := ⟨fun β => ⟨0, ConvexMeasurePiNs.exp_abs_iff_lem _⟩⟩
  obtain ⟨E, J, hd, hE, h_lin_indep_not_hyp⟩ := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.disjoint_exists_lem_58 (∀ β, ConvexMeasurePiNs.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, convex_measure_eq_lem_654 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ConvexMeasurePiNs.box (w β)) : ℤ)) (h_lin_indep_not_hyp h)

end Arithmetic2.E.ConvexMeasureNs106
