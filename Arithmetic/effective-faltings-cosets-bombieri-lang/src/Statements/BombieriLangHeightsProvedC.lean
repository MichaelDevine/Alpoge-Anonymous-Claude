import Statements.BombieriLangHeights
import Proofs.CoreArithmetic.DivisorialModelsCoreArithmetic2590

namespace SchemesCurvesNs260

theorem definitions_rfl_bridge :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic2.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.Arithmetic2.V.EffectiveForm.Specialises ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic2.V.SchemeSetting.IsDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.AbcStatement.Pair :=
  @_root_.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def wittDef_16 (P : _root_.AbcStatement.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.deriv_sum_eq_of_coeff_lem P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, wittDef_16 (toPair P) = P) ∧ ∀ P, toPair (wittDef_16 P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem scheme_iff_lem_8 (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.Arithmetic2.DivisorialModels.LangVojtaWith G :=
  ⟨fun h g P => h g (wittDef_16 P), fun h g P => h g (toPair P)⟩

theorem schemes_curves_iff_lem_102 : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @Arithmetic2.DivisorialModels.core_arithmetic_prop_lem_2724) :=
  ⟨fun h {P m k f} => h (wittDef_16 P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_5686) ∧
    (type_of% @Arithmetic2.DivisorialModels.core_arithmetic_prop_lem_2724)) :=
  and_congr (scheme_iff_lem_8 _) schemes_curves_iff_lem_102

theorem conjecture_proved_entry : BombieriLangHeights.WithForms :=
  iff.2 ⟨Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_5686, @Arithmetic2.DivisorialModels.core_arithmetic_prop_lem_2724⟩

end SchemesCurvesNs260
