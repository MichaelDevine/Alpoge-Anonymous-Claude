import Proofs.CoreArithmetic.CoreArithmeticNs1314CoreArithmetic2044
import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1546

open Corollaries Corollaries.AbelianHeightsNs156 NumberField Module CoreArithmeticNs1314

def IsAbelianHeightsLePred94 : ℕ → ℕ → ℕ → ℕ → ℕ := coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 ExplicitConstantsForm.coreArithmeticDef_1928

def coreArithmeticDef_2544 : ℕ → ℕ → ℕ → ℕ → ℕ := coreArithmeticDef_1956 linearRecurrenceDef_98 linearRecurrenceDef_146 ExplicitConstantsForm.sharpConstant

def coreArithmeticDef_1876 (e H d n : ℕ) : ℕ := IsAbelianHeightsLePred94 e H d n + coreArithmeticDef_2324 e H n

theorem core_arithmetic_eq_lem_11460 : CoreArithmeticFieldNs (abelianHeightsDef_544 IsAbelianHeightsLePred94) :=
  core_arithmetic_prop_lem_770 poly_eq_lem_2

theorem core_arithmetic_eq_lem_4050 :
    CoreArithmeticFieldNs36 (abelianHeightsDef_544 fun e H _ n => discrFinrankDef 1 1 e H n) :=
  core_arithmetic_eq_lem_18458 (by simpa only [finrank_self, Rat.numberField_discr, Int.natAbs_one] using discr_finrank_prop_lem ℚ)

theorem core_arithmetic_eq_lem_10046 : CoreArithmeticFieldNs10 (linearRecurrenceDef_162 coreArithmeticDef_2544 2) :=
  core_arithmetic_eq_lem_9022 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_8744 : CoreArithmeticFieldNs32 (linearRecurrenceDef_162 coreArithmeticDef_2544) :=
  core_arithmetic_eq_lem_15774 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_17898 : CoreArithmeticFieldNs16 (linearRecurrenceDef_162 coreArithmeticDef_2544) :=
  core_arithmetic_eq_lem_21876 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_18240 : CoreArithmeticFieldNs40 (linearRecurrenceDef_162 coreArithmeticDef_2544) :=
  core_arithmetic_eq_lem_18528 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_2634 : CoreArithmeticFieldNs2 (linearRecurrenceDef_162 coreArithmeticDef_2544 3) :=
  finrank_le_lem_276 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_8458 :
    CoreArithmeticFieldNs8 (sumDef_630 fun e H _ n => coreArithmeticDef_2324 e H n) ∧
      CoreArithmeticFieldNs4 (sumDef_630 fun e H _ n => coreArithmeticDef_2324 e H n) :=
  core_arithmetic_eq_lem_14832 abelian_heights_eq_lem_2666

theorem core_arithmetic_eq_lem_2726 : CoreArithmeticFieldNs14 (sumDef_630 IsAbelianHeightsLePred94) :=
  core_arithmetic_prop_lem_1260 poly_eq_lem_2

theorem core_arithmetic_prop_lem_1918 :
    CoreArithmeticFieldNs38 (sumDef_630 coreArithmeticDef_1876) ∧ CoreArithmeticFieldNs18 (sumDef_630 coreArithmeticDef_1876) ∧
      CoreArithmeticFieldNs28 (sumDef_630 coreArithmeticDef_1876) ∧ CoreArithmeticFieldNs26 (sumDef_630 coreArithmeticDef_1876) :=
  core_arithmetic_eq_lem_9900 poly_eq_lem_2 abelian_heights_eq_lem_2666

theorem core_arithmetic_eq_lem_2366 : CoreArithmeticFieldNs6 fun r => (r + 1) * (linearRecurrenceDef_162 coreArithmeticDef_2544 r + 1) :=
  core_arithmetic_eq_lem_20934 core_arithmetic_eq_lem_12702

theorem core_arithmetic_eq_lem_21808 : CoreArithmeticFieldNs34 (sumDef_630 coreArithmeticDef_1876) :=
  core_arithmetic_eq_lem_16180 poly_eq_lem_2 abelian_heights_eq_lem_2666

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1546
