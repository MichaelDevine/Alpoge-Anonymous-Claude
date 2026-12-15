module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2464
public import Proofs.CoreArithmetic.CorollariesProdMem174
public import Proofs.CoreArithmetic.CoreArithmeticNs1844Zmod88
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ZmodNeZero
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticDvd
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticDvdPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticLtPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticExistsPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844SumLe994
public import Proofs.CoreArithmetic.CoreArithmeticNs1844SqrtEq12
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.ExplicitInequalitiesSqrtLt
public import Proofs.CoreArithmetic.ExplicitInequalitiesAbsLe12
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart16

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

theorem computable_prop_lem_10 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsLogPrimeNcardNePred 10 (coreArithmeticDef_876 (K 63)) ∧ Computable coreArithmeticDef_876 :=
  ⟨core_arithmetic_prop_lem_2464 hK prod_mem_lem_174 core_arithmetic_lt_lem_304 core_arithmetic_eq_lem_19072
      core_arithmetic_exists_lem_1048
      (core_arithmetic_lt_lem_126 (core_arithmetic_eq_lem_4206 core_arithmetic_eq_lem_5080 core_arithmetic_eq_lem_23706)
        (core_arithmetic_le_lem_6624 core_arithmetic_exists_lem_682))
      core_arithmetic_eq_lem_5324 core_arithmetic_eq_lem_22926 core_arithmetic_eq_lem_4854,
    core_arithmetic_eq_lem_10060⟩

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
