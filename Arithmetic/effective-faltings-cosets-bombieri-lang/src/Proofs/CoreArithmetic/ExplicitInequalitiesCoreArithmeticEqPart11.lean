module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart74

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

theorem core_arithmetic_eq_lem_18520 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) : NaturalInequalityAt 1 (K 0) := by
  simpa using hK 0

theorem core_arithmetic_prop_lem_1084 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (h₁ : IsCoreArithmeticLePred68) (h₂ : IsLogLePred40) (h₃ : CoreArithmeticNs3072) :
    IsLogNeZeroPred2 (coreArithmeticDef_896 (K 0)) :=
  h₃ h₁ h₂ (K 0) (core_arithmetic_lt_lem_178 one_pos (core_arithmetic_eq_lem_18520 hK))

theorem core_arithmetic_prop_lem_846 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (h₁ : IsCoreArithmeticLePred68) (h₂ : CoreArithmeticNs860) :
    IsCoreArithmeticNeZeroPred2 (coreArithmeticDef_2020 (K 0)) :=
  h₂ h₁ (K 0) (core_arithmetic_lt_lem_338 one_pos (core_arithmetic_eq_lem_18520 hK))

theorem core_arithmetic_prop_lem_3002 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (h₁ : IsPolynomialRingsNeZeroPred28) (h₂ : IsCardAbsSumLePred) (h₃ : CoreArithmeticNs1956)
    (h₄ : CoreArithmeticNs338) (h₅ : CombinatoricsGraphNs224) :
    IsCardProdExistsPred8 (sumDef_372 K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => core_arithmetic_prop_lem_3228 (by positivity) (hK (k - 1)))

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
