import Statements.BombieriLangConjecture
import Proofs.General.AuxLemmas222

namespace BombieriLangConjectureProofB

theorem aux_eq_lem_11606 :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.aux_sym_5167.V.aux_sym_956.wedgeD_2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.aux_sym_5167.V.aux_sym_956.PluriFormInternal ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.aux_sym_5167.V.aux_sym_956.HasTrdeg2 ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.aux_sym_5167.V.aux_sym_956.IndependentRatios2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.OffBoundary2 ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.IsLogOnInternal ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.aux_sym_5167.AuxNs5459.AuxNs376.IsLogGeneralTypeInternal ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.aux_sym_5167.AuxNs5459.HyperbolicFiniteInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def auxDef_1636 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.aux_sym_5167.V.aux_sym_956.AuxNs400 k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  intermediate_field_fld_3 := Y.adjoin_x

def auxDef_12715 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.aux_sym_5167.V.aux_sym_956.AuxNs400 k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.intermediate_field_fld_3

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, auxDef_12715 (auxDef_1636 Y) = Y) ∧
      ∀ Y : _root_.aux_sym_5167.V.aux_sym_956.AuxNs400 k K, auxDef_1636 (auxDef_12715 Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem langVojtaGenerated_iff : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.aux_sym_5167.AuxNs5459.AuxNs376.LangVojtaGeneratedInternal :=
  ⟨fun h k K _ _ _ _ Y => h k K (auxDef_12715 Y), fun h k K _ _ _ _ Y => h k K (auxDef_1636 Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @aux_sym_5167.AuxNs5459.AuxNs376.aux_sym_1444) ∧ (type_of% @aux_sym_5167.AuxNs5459.hyperbolicFinite)) :=
  and_congr langVojtaGenerated_iff Iff.rfl

theorem aux_sym_8590 : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨aux_sym_5167.AuxNs5459.AuxNs376.aux_sym_1444, aux_sym_5167.AuxNs5459.hyperbolicFinite⟩

end BombieriLangConjectureProofB
