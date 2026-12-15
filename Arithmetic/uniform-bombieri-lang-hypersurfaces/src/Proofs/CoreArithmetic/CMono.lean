import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.CoreArithmetic.CMatrixSumProd
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3526.C
theorem mono {v : Prop} {n B B' : ℕ} (h : UniformPoints2.C.CoreArithmeticNs86 v n B) (l : B ≤ B') : UniformPoints2.C.CoreArithmeticNs86 v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (core_arithmetic_exists_lem_1230 : UniformPoints2.C.IsMonoProdLtPred) (finrank_lt_lem_64 : UniformPoints2.C.IsPolynomialRingsEqPred820) : UniformPoints2.C.CardNcardAbsStruct2 := fun n => mono (propIndicator (fun n b m z h => finrank_lt_lem_64 _ _ (core_arithmetic_exists_lem_1230 n b m z h)) n) (combinatorics_graph_le_lem_722 n)
end UniformPoints2.CoreArithmeticNs3526.C
