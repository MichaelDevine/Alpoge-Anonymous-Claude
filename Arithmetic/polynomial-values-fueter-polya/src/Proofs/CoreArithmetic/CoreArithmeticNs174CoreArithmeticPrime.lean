module
public import Proofs.CoreArithmetic.CoreArithmeticNs174CoreArithmeticEqPart2
public import Proofs.WittSubspace.WittSubspaceWeightsNs2WeightsMatrixLinearEq
public import Proofs.PolynomialRings.WittSubspaceWeightsNs4SuppSumMem
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittCoeffIff
public import Proofs.MatrixLinear.WittSubspaceWeightsNs4MvpolyPoly1162
public import Proofs.WittSubspace.WittSubspaceUniversalNs2UniversalWittMvpolyPoly
public import Proofs.WittSubspace.WittSubspaceNs558WittSubspace672
public import Proofs.MatrixLinear.WittSubspaceWeightsNs4MatrixLinearLe

@[expose] public section

namespace Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

theorem core_arithmetic_prop_of_prime_lem_46
    (prime_eq_lem_28 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceNs392 p K)
    (family : WittSubspaceNs48.WittMvpolyPolyStruct24) : IsWittSubspaceEqPred474 :=
  core_arithmetic_eq_lem_17944 (fun p _ => prime_eq_lem_22 p _ (prime_eq_lem_28 p _) (prime_prop_lem_24 p _ coeffNatDegSumDef_18)
    (prime_prop_lem_38 p _ (prime_lt_lem_12 p) coeffNatDegSumDef_18) (prime_prop_lem_16 p _ (prime_lt_lem_12 p) coeffNatDegSumDef_18) (SubmoduleTotDegStruct _)) family

end Arithmetic2.V.CoreArithmeticNs174
