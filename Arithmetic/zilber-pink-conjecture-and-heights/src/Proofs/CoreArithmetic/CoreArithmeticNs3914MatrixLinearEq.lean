import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLePart2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1282

namespace CoreArithmeticNs80
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ}

theorem matrix_linear_eq_lem_192 (h : ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ ConvexMeasureStruct116 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := ConvexMeasureNs1798.Lift.box (O := O) h hG hG' (O.convex_measure_prop_lem_1486 h hG)
  exact ⟨(O.convex_measure_prop_lem_1486 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.convex_measure_eq_lem_1910,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end CoreArithmeticNs80

theorem core_arithmetic_le_lem_1226 : CoreArithmeticNs80 := by
  intro p _ _ CoreArithmeticNs632 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, convex_measure_eq_lem_1910, flat⟩ := CoreArithmeticNs80.matrix_linear_eq_lem_192 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (core_arithmetic_eq_lem_5634 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨core_arithmetic_le_lem_6642 hj' le, ?_, ?_⟩
  · exact convex_measure_le_lem_4338 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' convex_measure_eq_lem_1910
  · exact core_arithmetic_le_lem_6642 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end Arithmetic2.E.CoreArithmeticNs3914
