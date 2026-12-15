import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic662Part2
import Proofs.WittSubspace.CoreArithmeticNs156WittMvpolyPoly
import Proofs.PolynomialRings.CoreArithmeticNs156PolynomialRingsLt
import Proofs.PolynomialRings.CoreArithmeticNs156PolynomialRingsNe
import Proofs.MatrixLinear.CoreArithmeticNs156MatrixLinearEq
import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceMem
import Proofs.WittSubspace.CoreArithmeticNs156Prime130
import Proofs.MatrixLinear.CoreArithmeticNs156MatrixLinearLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs156AbsEq646Part2
import Proofs.PolynomialRings.CombinatoricsGraphNs812CoreArithmetic452
import Proofs.WittSubspace.CombinatoricsGraphNs812WittSubspaceEq
import Proofs.MatrixLinear.CombinatoricsGraphNs812ArtinGaloisEq

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

theorem computable_eq_lem_776 (q : ℕ) : IsPrimeEqPred40 q (wittSubspaceDef_768 q) (wittSubspaceDef_748 q) (mvpolyPolyDef_960 q) :=
  core_arithmetic_prop_lem_662 (matrix_linear_eq_lem_13746 (polynomial_rings_eq_lem_3468 matrix_eq_lem_1810) polynomial_rings_ne_zero_lem_516) (matrix_linear_eq_lem_1654 witt_subspace_le_lem_1304 witt_subspace_eq_lem_2402)
    (fun q l => Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_608 2 q _ _ l
      (Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.coreArithmeticDef_452 2 (q + 1) (wittSubspaceDef_62 q) (wittSubspaceDef_584 q) (core_arithmetic_eq_lem_13274 q).1 (core_arithmetic_eq_lem_13274 q).2 l))
    (fun S N => Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812.witt_subspace_eq_lem_3472 S N) q

theorem computable_eq_lem_586 (q : ℕ) : Computable (wittSubspaceDef_748 q) := (core_arithmetic_eq_lem_7252 q).1

theorem computable_eq_lem_1316 (q : ℕ) : Computable (mvpolyPolyDef_960 q) := (core_arithmetic_eq_lem_7252 q).2

theorem computable_prop_lem_138 :
    Computable (wittSubspaceDef_748 3) ∧ Computable (mvpolyPolyDef_960 3) ∧ IsPrimeEqPred40 3 (wittSubspaceDef_768 3) (wittSubspaceDef_748 3) (mvpolyPolyDef_960 3) :=
  ⟨computable_eq_lem_586 3, computable_eq_lem_1316 3, computable_eq_lem_776 3⟩

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
