import Statements.BogomolovMiyaokaYauDefinitions
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEq
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CoreArithmeticNs3842

theorem conjecture_proved_entry : BogomolovMiyaokaYau.Statement :=
  SchemesCurvesNs224.iff.mpr ⟨Arithmetic2.Parshin.SchemeSetting.core_arithmetic_eq_lem_4654,
    Arithmetic2.Parshin.SchemeSetting.IsCombinatoricsGraphIffPred16.1,
    Arithmetic2.Parshin.SchemeSetting.IsCombinatoricsGraphIffPred16.2.1,
    Arithmetic2.Parshin.SchemeSetting.IsCombinatoricsGraphIffPred16.2.2.1,
    Arithmetic2.Parshin.SchemeSetting.IsCombinatoricsGraphIffPred16.2.2.2,
    Arithmetic2.Parshin.SchemeSetting.core_arithmetic_eq_lem_7100,
    Arithmetic2.Parshin.SchemeSetting.core_arithmetic_eq_lem_14212⟩

end CoreArithmeticNs3842
