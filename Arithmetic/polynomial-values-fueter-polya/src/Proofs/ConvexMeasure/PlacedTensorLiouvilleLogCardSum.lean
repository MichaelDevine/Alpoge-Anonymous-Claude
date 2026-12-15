module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart37

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

theorem log_card_sum_le_lem : ConvexMeasureNs454 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := FilteredRingGrading.convex_measure_eq_lem_262 (L := Z.M.Sub Unit) h
  have norm : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.ConvexMeasureNs1992 I → norm_integral_eq_of_measurable_lem (Z.F y) ^ 2 = ConvexMeasureNs406.integralDef_18 I y y := fun hy => by
    rw [(Z.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 Z.model ⟨I, hy⟩).2, hy.combinatorics_graph_eq_lem]
  rw [tensorLiouvilleDef_126, Z.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 Z.model hx hx' hc, ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact convex_measure_eq_lem_7228 (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem power_2 {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ) (h : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := Z.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := Z.M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i)
        ((Z.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun o => o.elim (fun _ => .mvpoly_poly_eq_lem_20) x
  have on : ∀ o j, (X o j).ConvexMeasureNs1992 (c.I j) := fun o j => by
    cases o
    exacts [ConvexMeasureNs406.combinatorics_graph_prop_lem_654, h _ j]
  rw [← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80, ← ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80]
  refine Z.rep.convex_measure_prop_of_matrix_lem_18 convex_measure_eq_lem_7592 Z.model (fun o => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.convex_measure_eq_lem_7032 (on o)).2) (fun o => (c.convex_measure_eq_lem_7032 (on o)).1)
    ⟨none, c.convex_measure_eq_lem_78.2, c.convex_measure_eq_lem_78.1⟩ (fun o => ?_)
    (fun w s β hw => Z.val_fld_6130 c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.convex_measure_eq_lem_7032 (on o)).2.inf_place_abs_iff_lem, ← (c.convex_measure_eq_lem_7032 (on o)).1.inf_place_abs_iff_lem, c.core_arithmetic_eq_lem_204 (on o)]

def convexMeasureDef_504 : ConvexMeasureNs210 ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 Z.model Z.gen).choose
  prop_fld_1460 := (Z.rep.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 Z.model Z.gen).choose_spec.1
  core_arithmetic_eq_lem_21950 g x a h := (Z.rep.convex_measure_eq_lem_5202 convex_measure_eq_lem_7592 Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.log_card_sum_le_lem
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 Z.model hx hξ
  add := Z.add
  lift := Z.lift
  convex_measure_eq_lem_3520 := Z.convex_measure_eq_lem_3520
  power := Z.power_2

end Full

end PlacedTensorLiouville
