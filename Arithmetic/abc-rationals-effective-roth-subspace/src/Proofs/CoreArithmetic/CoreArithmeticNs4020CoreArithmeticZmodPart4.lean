import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

private theorem core_arithmetic_prop_of_zmod_lem_16 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ L) ∧ MatrixLinearNs1134 (zmodZmodDef_138 p j ∘ L) ∧ Indep (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_138 p j ∘ L) :=
  convex_measure_iff_lem_102.1 (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hL (zmod_exists_of_bij_lem j))

private theorem core_arithmetic_eq_of_zmod_lem_154 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_138 p j ∘ L) := by
  rw [← (convex_measure_eq_zero_lem_1022 (core_arithmetic_prop_of_zmod_lem_16 hL).2.2).1]
  exact convex_measure_eq_lem_5488 (fun _ _ e => (zmod_exists_of_bij_lem j).1 e) fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, Function.comp, e]

private theorem zmod_prop_of_abs_lem {D : ConvexMeasureNs90 W} {η l : ℝ} (L : WittSubspaceNs138 D η l) :
    ∀ j (E : towerBound → ZMod (p ^ j)), MatrixLinearNs1134 E → IsAbsPropPred L j j E = IsMvpolyPolyIdealEqZeroPred12 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show IsAbsPropPred L 0 0 = L.G 0 from rfl, L.zero]
    exact ((convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (convex_measure_eq_zero_lem_312 ())).symm
  | j + 1, E, hE => by
    rw [core_arithmetic_eq_of_zmod_lem_154 hE, ← zmod_prop_of_abs_lem L j _ (core_arithmetic_prop_of_zmod_lem_16 hE).2.1]
    rfl

theorem core_arithmetic_eq_lem_578 : IsPrimeZmodEqPred2 := by
  intro p _ _ W _ j l η D L E hE
  exact zmod_prop_of_abs_lem L j E hE

end Arithmetic2.E.CoreArithmeticNs4020
