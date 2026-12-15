module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

theorem core_arithmetic_prop_lem_126 (h₁ : IsCoprimeExistsPred30) (h₂ : CoreArithmeticNs1476)
    (h₃ : IsCoreArithmeticExistsPred128) (h₄ : CoreArithmeticNs256) (h₅ : CoreArithmeticNs3274)
    (h₆ : CoreArithmeticNs1494) (h₇ : CoreArithmeticNs1724) {K : ℕ → ℕ} {κ C : ℕ}
    (hK : IsCoreArithmeticEqPred1018 K) (hN : IsAbsSumProdEqZeroPred 4 κ C) :
    IsCoreArithmeticLePred76 (coreArithmeticDef_772 (K 0) κ C) :=
  h₇ h₁ h₂ h₃ h₄ h₅ h₆ K κ C hK hN

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
