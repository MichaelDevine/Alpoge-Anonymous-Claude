import Proofs.CoreArithmetic.DCoreArithmeticEqPart5
import Proofs.CoreArithmetic.DCoreArithmetic2104
import Proofs.MatrixLinear.DWeightWeightedHomogIff
import Proofs.WittSubspace.DWittSubspaceLePart3
import Proofs.MatrixLinear.DDerivativeMvpolyPolyDeriv
import Proofs.PolynomialRings.DMvpolyPoly704
import Proofs.MatrixLinear.DRingMatrixLinearEq
import Proofs.PolynomialRings.DBoxPolynomialRingsEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphShiftNShiftInfPlaceFinrank
import Proofs.WittSubspace.DDegreesWittSubspace56
import Proofs.CoreArithmetic.DComputableEq268
import Proofs.CoreArithmetic.DCoreArithmeticComputable
import Proofs.PolynomialRings.PolynomialRingsNs1256PolynomialRingsNs232
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart6

namespace Arithmetic2.D
open E

theorem core_arithmetic_eq_lem_774 : IsWittMvpolyPolyLtPred18 := core_arithmetic_eq_lem_4200 (witt_subspace_prop_of_coeff_lem core_arithmetic_eq_lem_22398 matrix_linear_prop_of_coeff_lem_6)

def coreArithmeticDef_2850 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  wittSubspaceDef_410 (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) matrix_linear_prop_of_prime_lem_26) (mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704)
    (abelianHeightsDef_626 combinatoricsGraphDef_424)

theorem core_arithmetic_eq_lem_9600 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) : IsMvpolyPolyDiscrExistsPred8 (coreArithmeticDef_2850 matrix_linear_prop_of_prime_lem_26) :=
  core_arithmetic_prop_lem_2104 (combinatorics_graph_eq_lem_1150 combinatorics_graph_eq_lem_4462) hq (fun h2 hr hs => matrix_linear_prop_lem_2338 h2 hr hs)
    (polynomial_rings_prop_lem_1188 matrix_linear_eq_lem_8112 exp_le_lem_616 matrix_linear_eq_lem_12250 prime_eq_lem_190 core_arithmetic_eq_lem_5576)

def coreArithmeticDef_2164 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := ComplexAnalyticNs58 constantZero blockSize (coreArithmeticDef_2850 matrix_linear_prop_of_prime_lem_26)

theorem core_arithmetic_eq_lem_24122 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) : IsPolynomialRingsEqPred228 (coreArithmeticDef_2164 matrix_linear_prop_of_prime_lem_26) :=
  polynomial_rings_prop_lem_1460 core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326 (core_arithmetic_eq_lem_9600 hq) core_arithmetic_eq_lem_774 witt_subspace_le_lem_786

theorem computable_eq_lem_1172 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) : IsPolynomialRingsExistsPred120 :=
  fun a N d => ⟨_, core_arithmetic_eq_lem_24122 hq a N d⟩

theorem computable_eq_lem_724 : Computable constantZero :=
  CoreArithmeticNs190.core_arithmetic_eq_lem_12588.2 _ _ ConstantFamily.computable_eq_lem_1272 CoreArithmeticNs190.core_arithmetic_eq_lem_12588.1

def IsComputableEqPred76 : Prop := ∀ matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => coreArithmeticDef_2850 matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2)

theorem core_arithmetic_prop_of_computable_lem_30 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) (hc : IsComputableEqPred76)
    (h_computable_hyp_22 : Computable (fun q : ℕ × ℕ × ℕ => matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2)) : IsComputableExistsPred124 :=
  core_arithmetic_prop_of_computable_lem_36 computable_eq_lem_1140 computable_eq_lem_724 (CoreArithmeticNs190.computable_eq_lem_276 CoreArithmeticNs190.core_arithmetic_eq_lem_10444 CoreArithmeticNs190.core_arithmetic_eq_lem_4956) (hc matrix_linear_prop_of_prime_lem_26 h_computable_hyp_22) core_arithmetic_eq_lem_1372
    core_arithmetic_prop_lem_326 (core_arithmetic_eq_lem_9600 hq) core_arithmetic_eq_lem_774 witt_subspace_le_lem_786

theorem computable_eq_lem_896 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) : PolynomialRingsNs1256.IsPolynomialRingsExistsPred278 :=
  PolynomialRingsNs1256.polynomial_rings_eq_lem_1126 (computable_eq_lem_1172 hq)

theorem core_arithmetic_prop_of_computable_lem_24 {matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ} (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) (hc : IsComputableEqPred76)
    (h_computable_hyp_22 : Computable (fun q : ℕ × ℕ × ℕ => matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2)) : PolynomialRingsNs1256.IsComputableExistsPred184 :=
  PolynomialRingsNs1256.polynomial_rings_eq_lem_3328 (core_arithmetic_prop_of_computable_lem_30 hq hc h_computable_hyp_22)

end Arithmetic2.D
