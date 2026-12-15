module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

variable {T : ℕ → ℕ → ℕ}

theorem core_arithmetic_prop_lem_2164 (hT : IsCoreArithmeticLePred368 T) (h : CoreArithmeticNs1514) :
    IsSeparableCoeffNatDegNeZeroPred (coreArithmeticDef_736 T) :=
  h T hT

theorem core_arithmetic_prop_lem_3380 (hT : IsCoreArithmeticLePred368 T) (h₁ : CoreArithmeticNs1514)
    (h₂ : CoreArithmeticNs474) (h₃ : LinearRecurrenceNs74) :
    IsProdLePred26 (coreArithmeticDef_2654 T) :=
  h₃ h₂ _ (h₁ T hT)

theorem core_arithmetic_prop_lem_3088 (hT : IsCoreArithmeticLePred368 T) (h₁ : CoreArithmeticNs1514)
    (h₂ : CoreArithmeticNs474) (h₃ : LinearRecurrenceNs74) (h₄ : CoreArithmeticNs3148)
    (h₅ : CoreArithmeticNs3102) (h₆ : CoreArithmeticNs2432) :
    IsProdLePred6 (coreArithmeticDef_1742 T) :=
  h₆ h₄ h₅ _ (core_arithmetic_prop_lem_3380 hT h₁ h₂ h₃)

theorem core_arithmetic_prop_lem_1234 (hT : IsCoreArithmeticLePred368 T) (h₁ : CoreArithmeticNs1514) (h₂ : CoreArithmeticNs296)
    (h₃ : CombinatoricsGraphNs188) (h₄ : CoreArithmeticNs776) : IsPrimeSeparableCoeffNeZeroPred (coreArithmeticDef_1828 T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
