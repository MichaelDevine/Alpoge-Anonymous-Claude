import Statements.BombieriLangConjecture
import Proofs.CoreArithmetic.DivisorialModelsCoreArithmetic2590

namespace SchemesCurvesNs496

theorem definitions_rfl_bridge :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic2.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic2.V.SchemeSetting.wedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic2.V.SchemeSetting.PluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic2.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic2.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic2.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic2.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic2.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.Arithmetic2.V.SchemeSetting.BigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def schemeDef_26 {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def schemeDef_256 {k : Type} [Field k] (V : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, schemeDef_256 (schemeDef_26 V) = V) ∧
      ∀ V : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k, schemeDef_26 (schemeDef_256 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem scheme_iff_lem_26 : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.Arithmetic2.V.SchemeSetting.BombieriLang :=
  ⟨fun h k _ _ V => h k (schemeDef_256 V), fun h k _ _ V => h k (schemeDef_26 V)⟩

theorem scheme_iff_lem_8 (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.Arithmetic2.V.SchemeSetting.BombieriLangWith G :=
  ⟨fun h g k _ _ θ V => h g k θ (schemeDef_256 V), fun h g k _ _ θ V => h g k θ (schemeDef_26 V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_15902) ∧ (type_of% @Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_21020)) :=
  and_congr scheme_iff_lem_26 (scheme_iff_lem_8 _)

theorem conjecture_proved_entry : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_15902, Arithmetic2.DivisorialModels.core_arithmetic_eq_lem_21020⟩

end SchemesCurvesNs496
