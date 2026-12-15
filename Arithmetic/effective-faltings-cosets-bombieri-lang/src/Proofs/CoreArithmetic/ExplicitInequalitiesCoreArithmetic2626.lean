module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic988
public import Proofs.CoreArithmetic.CoreArithmeticNs1844LinearRecurrenceEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticEqPart3
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1844CardLe666
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CombinatoricsGraphLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart3
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart9
public import Proofs.CoreArithmetic.ExplicitInequalitiesComputableEq468

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

theorem core_arithmetic_prop_lem_2626 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsNcardAbsLePred24 (coreArithmeticDef_2574 K) :=
  core_arithmetic_prop_lem_988 hK supp_prod_mem_lem (abs_exists_lem_50 core_arithmetic_le_lem_6702) core_arithmetic_eq_lem_2646
    core_arithmetic_eq_lem_22254

theorem core_arithmetic_prop_lem_1568 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsCoreArithmeticLePred126 (coreArithmeticDef_2738 K) :=
  core_arithmetic_prop_lem_2236 hK core_arithmetic_le_lem_2578

theorem computable_prop_lem_72 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (coreArithmeticDef_2574 K) :=
  computable_eq_lem_1276 K hK

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
