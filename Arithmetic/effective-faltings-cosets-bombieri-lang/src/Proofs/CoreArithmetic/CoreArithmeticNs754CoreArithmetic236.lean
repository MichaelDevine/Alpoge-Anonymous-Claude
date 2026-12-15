import Proofs.CoreArithmetic.CoreArithmeticNs608CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2050CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1084CoreArithmetic2944
import Proofs.CoreArithmetic.CoreArithmeticNs2418CoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs754

open Corollaries CoreArithmeticNs1314 CoreArithmeticNs1546

def coreArithmeticDef_236 (_ : Unit) :=
  (abelianHeightsDef_24, abelianHeightsDef_698, abelianHeightsDef_658,
    abelianHeightsDef_478, abelianHeightsDef_330, abelianHeightsDef_248,
    abelianHeightsDef_774, abelianHeightsDef_796, szpiroFieldSharpConst,
    abelianHeightsDef_392, abelianHeightsDef_710, abelianHeightsDef_520)

def coreArithmeticDef_2734 (_ : Unit) :=
  (CoreArithmeticNs242.coreArithmeticDef_2560, CoreArithmeticNs242.coreArithmeticDef_386, CoreArithmeticNs242.coreArithmeticDef_1998,
    CoreArithmeticNs242.coreArithmeticDef_2046, CoreArithmeticNs242.coreArithmeticDef_2240, CoreArithmeticNs242.coreArithmeticDef_316,
    CoreArithmeticNs242.IsSumLePred52, CoreArithmeticNs242.coreArithmeticDef_1036, CoreArithmeticNs242.coreArithmeticDef_720,
    CoreArithmeticNs242.coreArithmeticDef_2912, IsPrimeSpectrumFinPlaceIdealNormNeZeroPred, IsCoreArithmeticLePred64)

def coreArithmeticDef_1736 (_ : Unit) :=
  (artinGaloisDef_1456, IsCombinatoricsGraphEqPred12, linearRecurrenceDef_180,
    sumDef_58, abelianHeightsDef_788, abelianHeightsDef_842,
    abelianHeightsDef_488, abelianHeightsDef_768, abelianHeightsDef_456,
    AbelianHeightsNs156.abelianHeightsDef_544, AbelianHeightsNs156.sumDef_630, AbelianHeightsNs156.linearRecurrenceDef_162)

def coreArithmeticDef_1028 (_ : Unit) :=
  (ArtinGaloisNs2296.linearRecurrenceDef_228, ArtinGaloisNs2296.coreArithmeticDef_524, ArtinGaloisNs2296.coreArithmeticDef_1662,
    ArtinGaloisNs2296.coreArithmeticDef_2700, linearRecurrenceDef_48, linearRecurrenceDef_16,
    linearRecurrenceDef_222, sumDef_140, abelianHeightsDef_630,
    IsCombinatoricsGraphLePred2, linearRecurrenceDef_134, natDegDef_10)

def coreArithmeticDef_494 (_ : Unit) :=
  (abelianHeightsDef_524, sumDef_268, linearRecurrenceDef_40,
    linearRecurrenceDef_56, sumDef_310, linearRecurrenceDef_58,
    linearRecurrenceDef_66, IsAbsNeZeroPred44, abelianHeightsDef_252,
    abelianHeightsDef_462, PolynomialRingsNs518.ExplicitInequalities.coreArithmeticDef_1570, CoreArithmeticNs3664.coreArithmeticDef_1060)

def computableDef (_ : Unit) :=
  (CoreArithmeticNs3664.coreArithmeticDef_682)

theorem core_arithmetic_eq_of_computable_lem_2 :
    Computable fun p : ℕ × ℕ × ℕ => coreArithmeticDef_2324 p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (LinearRecurrenceNs154.ExplicitInequalities.computable_eq_lem_88.2.1.comp .fst (Computable.snd.comp .snd))

theorem core_arithmetic_eq_of_computable_lem_106 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => IsAbelianHeightsLePred94 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  core_arithmetic_eq_of_computable_lem_86 ExplicitConstantsForm.core_arithmetic_eq_lem_6564.to_comp

theorem core_arithmetic_eq_of_computable_lem_82 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => coreArithmeticDef_2544 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  core_arithmetic_eq_of_computable_lem_4 ExplicitConstantsForm.core_arithmetic_eq_lem_11346.to_comp

theorem computable_eq_lem_1086 : Computable (AbelianHeightsNs156.abelianHeightsDef_544 IsAbelianHeightsLePred94) :=
  (AbelianHeightsNs156.computable_prop_lem_14 core_arithmetic_eq_of_computable_lem_106).2.1

theorem computable_eq_lem_400 : Computable (AbelianHeightsNs156.linearRecurrenceDef_162 coreArithmeticDef_2544) :=
  (AbelianHeightsNs156.computable_prop_lem_14 core_arithmetic_eq_of_computable_lem_82).1

theorem core_arithmetic_eq_of_computable_lem_110 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      ArtinGaloisNs2296.coreArithmeticDef_1662 coreArithmeticDef_2324 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (ArtinGaloisNs2296.core_arithmetic_eq_lem_14250 _ core_arithmetic_eq_of_computable_lem_2).1

theorem core_arithmetic_eq_of_computable_lem_68 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      ArtinGaloisNs2296.linearRecurrenceDef_228 coreArithmeticDef_2544 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ArtinGaloisNs2296.core_arithmetic_eq_lem_17766 _ core_arithmetic_eq_of_computable_lem_82

theorem computable_prop_lem_88 : Computable (abelianHeightsDef_658 ExplicitConstantsForm.integerConstant) :=
  (computable_eq_lem_1046 _ ExplicitConstantsForm.core_arithmetic_eq_lem_20860.to_comp).2.2.1

theorem computable_eq_lem_350 : Computable₂ (szpiroFieldSharpConst ExplicitConstantsForm.sharpConstant) :=
  (computable_eq_lem_524 _ ExplicitConstantsForm.core_arithmetic_eq_lem_11346.to_comp).2.1

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs754
