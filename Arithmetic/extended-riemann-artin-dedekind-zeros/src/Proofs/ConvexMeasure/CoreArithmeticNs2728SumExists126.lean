module

public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphPred4

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CoreArithmeticNs2728
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem sum_exists_lem_126 {κ : Type} [Fintype κ] (A : κ → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ j, A j ω) ≤ ∑ j, card_abs_prod_le_lem (A j) := by
  unfold card_abs_prod_le_lem
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end AnalyticZeroFree.Field.CoreArithmeticNs2728
