module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic126
public import Proofs.CoreArithmetic.CoreArithmeticNs1844CoreArithmeticExists
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.ExplicitInequalitiesAbelianHeightsLe
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticDvdPart2
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic1736
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticDvd
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNePart2
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNot
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart19

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

theorem core_arithmetic_prop_lem_2040 {K : ℕ → ℕ} {κ C : ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (hN : IsAbsSumProdEqZeroPred 4 κ C) : IsCoreArithmeticLePred76 (coreArithmeticDef_772 (K 0) κ C) :=
  core_arithmetic_prop_lem_126 core_arithmetic_eq_lem_24550 core_arithmetic_ne_zero_lem_770 core_arithmetic_eq_lem_19114
    core_arithmetic_ne_zero_lem_616 core_arithmetic_eq_lem_22056 core_arithmetic_ne_zero_lem_246 core_arithmetic_ne_zero_lem_342 hK hN

theorem core_arithmetic_prop_lem_2422 {K : ℕ → ℕ} {κ C : ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (hN : IsAbsSumProdEqZeroPred 4 κ C) : Arithmetic2.CoreArithmeticNs1844.IsCoreArithmeticExistsPred348 :=
  ⟨_, core_arithmetic_prop_lem_2040 hK hN⟩

theorem core_arithmetic_eq_of_computable_lem_54 :
    Computable fun p : ℕ × ℕ × ℕ => coreArithmeticDef_772 p.1 p.2.1 p.2.2 :=
  core_arithmetic_eq_lem_25784

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
