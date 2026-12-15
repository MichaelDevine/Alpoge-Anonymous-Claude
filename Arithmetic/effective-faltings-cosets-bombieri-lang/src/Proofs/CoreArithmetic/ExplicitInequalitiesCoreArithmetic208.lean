module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2626
public import Proofs.CoreArithmetic.ExplicitInequalitiesComputable10
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart13
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic646
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic666
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2040
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2234
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticEqPart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_prop_lem_208 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) :
    IsCoreArithmeticLePred28 (coreArithmeticDef_2234 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact abs_eq_lem_606 (K 9) (Corollaries.core_arithmetic_eq_lem_24254 (by norm_num) h')

theorem core_arithmetic_prop_lem_2800 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) (hT : IsCoreArithmeticLePred368 T) :
    IsTendstoAbsExistsPred (coreArithmeticDef_2654 T) ∧ IsProdLePred6 (coreArithmeticDef_1742 T) ∧
      IsNcardAbsLePred24 (coreArithmeticDef_2574 K) ∧ IsCoreArithmeticLePred126 (coreArithmeticDef_2738 K) ∧
      IsCoreArithmeticLePred28 (coreArithmeticDef_2234 K) ∧
      IsLogNeZeroPred2 (coreArithmeticDef_896 (K 0)) ∧
      IsCoreArithmeticNeZeroPred2 (coreArithmeticDef_2020 (K 0)) ∧ IsPrimeSeparableCoeffNeZeroPred (coreArithmeticDef_1828 T) ∧
      IsCardProdExistsPred8 (sumDef_372 K) ∧ IsLogPrimeNcardNePred 10 (coreArithmeticDef_876 (K 63)) :=
  ⟨core_arithmetic_prop_lem_666 (core_arithmetic_prop_lem_3824 hT), core_arithmetic_prop_lem_952 hT,
    core_arithmetic_prop_lem_2626 hK, core_arithmetic_prop_lem_1568 hK, core_arithmetic_prop_lem_208 hK, 
    core_arithmetic_prop_lem_646 hK, core_arithmetic_prop_lem_3096 hK, computable_eq_lem_676 hT, core_arithmetic_prop_lem_1258 hK,
    (computable_prop_lem_10 hK).1⟩

theorem computable_eq_lem_346 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (sumDef_286 (coreArithmeticDef_2654 T)) ∧ Computable₂ (coreArithmeticDef_1742 T) ∧
      Computable (coreArithmeticDef_2574 K) ∧ Computable (coreArithmeticDef_896 (K 0)) ∧
      Computable₂ (coreArithmeticDef_2020 (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_1828 T x.1 x.2.1 x.2.2) ∧
      Computable (sumDef_372 K) ∧ Computable coreArithmeticDef_876 :=
  have hR := computable_eq_lem_1226 hT
  have hP := computable_prop_lem_84 hK
  ⟨computable_prop_lem_40 hR.2.1, hR.2.2.1, computable_prop_lem_72 hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    core_arithmetic_eq_lem_10060⟩

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
