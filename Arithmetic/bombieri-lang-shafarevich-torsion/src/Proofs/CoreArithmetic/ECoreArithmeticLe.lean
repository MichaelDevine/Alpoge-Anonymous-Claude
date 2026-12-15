import Proofs.CoreArithmetic.ECoreArithmeticEqPart14
import Proofs.PolynomialRings.EAuxiliaryConstant

noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville

def IsCoreArithmeticLePred436 : Prop := ∀ n m : ℕ, n ≤ m → ConvexMeasureNs1716 2000 n ≤ auxiliaryConstant m

def IsAbsExistsPred326 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
    ∃ W : CombinatoricsGraphNs232 d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = combinatoricsGraphDef_180 2000 n ∧ W.C = coreArithmeticDef_1114 2000 n ∧ W ∈ {W : CombinatoricsGraphNs232 d n | MatrixLinearNs2180 ≤ W.t}

theorem core_arithmetic_eq_lem_7842 (hW : IsAbsExistsPred22) (hF : IsCoreArithmeticLePred436) : IsAbsExistsPred326 := by
  intro A d hd n m J hnm matrix_eq_zero_lem_168
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) matrix_eq_zero_lem_168

end Arithmetic2.E
