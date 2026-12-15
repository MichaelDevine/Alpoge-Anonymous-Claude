import Statements.BombieriLangConjecture
import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart2

namespace SchemesCurvesNs696

theorem definitions_rfl_bridge :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic2.V.SchemeSetting.wedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic2.V.SchemeSetting.PluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic2.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic2.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.Arithmetic2.Hyperbolic.Log2.OffBoundary ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.Arithmetic2.Hyperbolic.Log2.IsLogOn ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.Arithmetic2.Hyperbolic.Log2.IsLogGeneralType ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.Arithmetic2.Hyperbolic.HyperbolicFinite :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def schemeDef_26 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.adjoin_x

def schemeDef_256 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.adjoin_x

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, schemeDef_256 (schemeDef_26 Y) = Y) ∧
      ∀ Y : _root_.Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 k K, schemeDef_26 (schemeDef_256 Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem schemes_curves_iff_lem_158 : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.Arithmetic2.Hyperbolic.Log2.LangVojtaGenerated :=
  ⟨fun h k K _ _ _ _ Y => h k K (schemeDef_256 Y), fun h k K _ _ _ _ Y => h k K (schemeDef_26 Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @Arithmetic2.Hyperbolic.Log2.core_arithmetic_eq_lem_2986) ∧ (type_of% @Arithmetic2.Hyperbolic.artin_galois_eq_lem_3464)) :=
  and_congr schemes_curves_iff_lem_158 Iff.rfl

theorem conjecture_proved_entry : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨Arithmetic2.Hyperbolic.Log2.core_arithmetic_eq_lem_2986, Arithmetic2.Hyperbolic.artin_galois_eq_lem_3464⟩

end SchemesCurvesNs696
