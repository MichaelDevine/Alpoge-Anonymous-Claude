module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2164
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdMem294
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart21
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoeffLe134
public import Proofs.LinearRecurrence.ExplicitInequalitiesMvpolyPolyMvpoly
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart22
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesAbsLe1934
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart8
public import Proofs.CoreArithmetic.ExplicitInequalitiesComputableEq1218

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

variable {T : ℕ → ℕ → ℕ}

theorem core_arithmetic_eq_lem_13282 (hT : IsCoreArithmeticLePred368 T) : IsSeparableCoeffNatDegNeZeroPred (coreArithmeticDef_736 T) :=
  core_arithmetic_prop_lem_2164 hT core_arithmetic_eq_lem_20844

theorem core_arithmetic_prop_lem_3824 (hT : IsCoreArithmeticLePred368 T) :
    IsProdLePred26 (coreArithmeticDef_2654 T) :=
  core_arithmetic_prop_lem_3380 hT core_arithmetic_eq_lem_20844 core_arithmetic_eq_lem_25002 linear_recurrence_eq_lem_926

theorem core_arithmetic_prop_lem_952 (hT : IsCoreArithmeticLePred368 T) :
    IsProdLePred6 (coreArithmeticDef_1742 T) :=
  core_arithmetic_prop_lem_3088 hT core_arithmetic_eq_lem_20844 core_arithmetic_eq_lem_25002 linear_recurrence_eq_lem_926
    prod_mem_lem_348 prod_le_lem_88 core_arithmetic_eq_lem_20668

theorem computable_eq_lem_676 (hT : IsCoreArithmeticLePred368 T) : IsPrimeSeparableCoeffNeZeroPred (coreArithmeticDef_1828 T) :=
  core_arithmetic_prop_lem_1234 hT core_arithmetic_eq_lem_20844 core_arithmetic_eq_lem_16376 abs_le_lem_1856 core_arithmetic_eq_lem_19850

theorem computable_eq_lem_1226 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_736 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (coreArithmeticDef_2654 T) ∧ Computable₂ (coreArithmeticDef_1742 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_1828 T x.1 x.2.1 x.2.2) :=
  computable_eq_lem_734 T hT

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
