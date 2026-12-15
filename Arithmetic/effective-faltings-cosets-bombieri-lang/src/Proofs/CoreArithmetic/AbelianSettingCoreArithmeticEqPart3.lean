import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398
import Proofs.AbelianHeights.AbelianSettingAbelianHeights818
import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst

namespace AbelianSetting

open NumberField

theorem core_arithmetic_eq_lem_8948 : IsSchemesCurvesExistsPred54 := by
  intro K _ A
  obtain ⟨IsCombinatoricsGraphIffPred16, lists⟩ := core_arithmetic_eq_lem_14858
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, core_arithmetic_prop_lem_162⟩ := IsCombinatoricsGraphIffPred16.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (core_arithmetic_prop_lem_162 A).2.2.1.toFinset
  have good : A.AbsStruct18 A.primeSpectrumDef_2 δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, polynomialRingsDef_824⟩ :=
    (((lists _ _).1 Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_8148).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := polynomialRingsDef_824
  exact ⟨_, ⟨c⟩⟩

end AbelianSetting
