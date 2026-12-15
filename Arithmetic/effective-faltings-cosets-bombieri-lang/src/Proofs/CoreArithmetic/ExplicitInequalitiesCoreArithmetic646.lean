module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart11
public import Proofs.CoreArithmetic.CoreArithmeticNs1844PrimeSubset2
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ExpLe570
public import Proofs.CoreArithmetic.ExplicitInequalitiesLogLe1440
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNe
public import Proofs.CoreArithmetic.ExplicitInequalitiesCardSumProd
public import Proofs.CoreArithmetic.ExplicitInequalitiesLogAbsNe
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart4
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesMvpolyPolySupp
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart5
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart23

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

theorem core_arithmetic_prop_lem_646 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsLogNeZeroPred2 (coreArithmeticDef_896 (K 0)) :=
  core_arithmetic_prop_lem_1084 hK prime_subset_lem_2 abs_lt_lem_368
    core_arithmetic_lt_lem_566

theorem core_arithmetic_prop_lem_3096 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsCoreArithmeticNeZeroPred2 (coreArithmeticDef_2020 (K 0)) :=
  core_arithmetic_prop_lem_846 hK prime_subset_lem_2 core_arithmetic_eq_lem_23036

theorem core_arithmetic_prop_lem_1258 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsCardProdExistsPred8 (sumDef_372 K) :=
  core_arithmetic_prop_lem_3002 hK witt_subspace_lt_lem_118 abs_prod_le_lem_12 core_arithmetic_eq_lem_21630
    core_arithmetic_exists_lem_978 combinatorics_graph_eq_lem_1502

theorem computable_prop_lem_84 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (coreArithmeticDef_896 (K 0)) ∧ Computable₂ (coreArithmeticDef_2020 (K 0)) ∧
      Computable (sumDef_372 K) := by
  obtain ⟨hF, hP⟩ := core_arithmetic_eq_lem_20858
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    core_arithmetic_eq_lem_25170.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
