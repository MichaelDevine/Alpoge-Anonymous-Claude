module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart13
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart19

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_eq_lem_15306 : IsAbelianHeightsIffPred10 ∧ IsAnalyticOrderEqZeroPred ∧ IsNormAbsLePred6 ∧ IsAbelianHeightsEqPred250 :=
  ⟨core_arithmetic_eq_lem_5572, discr_ne_zero_lem_10, core_arithmetic_eq_lem_15726, core_arithmetic_ne_zero_lem_430⟩

theorem core_arithmetic_prop_lem_458 :
    IsAbelianHeightsIffPred10 ∧ IsAnalyticOrderEqZeroPred ∧ IsNormAbsLePred6 ∧ IsAbelianHeightsEqPred250 ∧ IsAbelianHeightsExistsPred18 ∧ IsCardEqZeroPred4 :=
  ⟨core_arithmetic_eq_lem_5572, discr_ne_zero_lem_10, core_arithmetic_eq_lem_15726, core_arithmetic_ne_zero_lem_430, core_arithmetic_eq_lem_14348,
    core_arithmetic_eq_lem_4376⟩

end Corollaries
