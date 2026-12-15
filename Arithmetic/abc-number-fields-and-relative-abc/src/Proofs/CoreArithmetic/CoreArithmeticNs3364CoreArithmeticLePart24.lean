import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7
import Proofs.CoreArithmetic.ConvexMeasureNs1788CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticPrime

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_le_lem_5446 {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have abelian_heights_eq_lem_2914 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end Arithmetic2.E.CoreArithmeticNs3364
