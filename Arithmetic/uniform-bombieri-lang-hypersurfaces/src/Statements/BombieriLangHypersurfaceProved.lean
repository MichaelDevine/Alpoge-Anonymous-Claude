import Statements.BombieriLangHypersurface
import Proofs.PolynomialRings.ProjectiveHeightsGeneralOver
import Proofs.SchemesCurves.SchemeSettingSizedDataExist

namespace SchemesCurvesNs722

theorem definitions_rfl_bridge :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic2.V.EffectiveForm.Bounded2 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic2.V.EffectiveForm.Exceptional ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic2.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic2.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic2.V.SchemeSetting.wedgeD ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic2.V.SchemeSetting.PluriForm ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic2.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic2.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic2.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic2.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic2.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.Arithmetic2.V.SchemeSetting.BigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def schemeDef_26 {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def schemeDef_256 {k : Type} [Field k] (V : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, schemeDef_256 (schemeDef_26 V) = V) ∧
      ∀ V : _root_.Arithmetic2.V.SchemeSetting.PolynomialRingsNs1224 k, schemeDef_26 (schemeDef_256 V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem schemes_curves_iff_lem_64 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.Arithmetic2.DivisorialModels.OneHypersurface G :=
  ⟨fun h g k _ _ θ V => h g k θ (schemeDef_256 V), fun h g k _ _ θ V => h g k θ (schemeDef_26 V)⟩

theorem polynomial_rings_iff_lem_558 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.Arithmetic2.ProjectiveHeights.GeneralOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (schemeDef_256 V), fun h g k _ _ θ V => h g k θ (schemeDef_26 V)⟩

theorem scheme_iff_lem (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.Arithmetic2.ProjectiveHeights.OneHypersurfaceOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (schemeDef_256 V), fun h g k _ _ θ V => h g k θ (schemeDef_26 V)⟩

theorem scheme_iff_lem_38 : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.Arithmetic2.V.SchemeSetting.SizedDataExist :=
  ⟨fun h k _ _ V => h k (schemeDef_256 V), fun h k _ _ V => h k (schemeDef_26 V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @Arithmetic2.DivisorialModels.artin_galois_eq_lem_8562) ∧
    ((type_of% @Arithmetic2.ProjectiveHeights.polynomial_rings_eq_lem_3466) ∧ (type_of% @Arithmetic2.ProjectiveHeights.polynomial_rings_eq_lem_3962)) ∧
      (type_of% @Arithmetic2.V.SchemeSetting.schemes_curves_eq_lem_3468)) :=
  and_congr (schemes_curves_iff_lem_64 _) (and_congr (and_congr (polynomial_rings_iff_lem_558 _) (scheme_iff_lem _)) scheme_iff_lem_38)

theorem conjecture_proved_entry : BombieriLangHypersurface.Statement :=
  iff.2 ⟨Arithmetic2.DivisorialModels.artin_galois_eq_lem_8562, ⟨Arithmetic2.ProjectiveHeights.polynomial_rings_eq_lem_3466,
    Arithmetic2.ProjectiveHeights.polynomial_rings_eq_lem_3962⟩, Arithmetic2.V.SchemeSetting.schemes_curves_eq_lem_3468⟩

end SchemesCurvesNs722
