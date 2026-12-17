import Statements.EffectiveMordell
import Proofs.NumberField.NumberFieldMvpolyPoly64
import Proofs.Scheme.SchemeNumberFieldKaehler9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IntermediateFieldMvpolyNs55

theorem aux_eq_lem_11606 :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.aux_sym_5167.AuxNs5932.aux_sym_4014 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.aux_sym_5167.AuxNs5932.aux_sym_9762 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.aux_sym_5167.AuxNs5932.AuxNs3968 ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.aux_sym_5167.AuxNs5932.auxDef_9401 ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.aux_sym_5167.AuxNs1710.AuxNs1909 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.aux_sym_5167.AuxNs2369.submoduleDef_49 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.aux_sym_5167.AuxNs2369.aux_sym_391 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.aux_sym_5167.AuxNs2369.aux_sym_5398 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev auxDef_7050 {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.aux_sym_5167.AuxNs2369 F :=
  @_root_.aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev auxDef_11575 {F : Type} [Field F] (C : _root_.aux_sym_5167.AuxNs2369 F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, auxDef_11575 (auxDef_7050 C) = C ∧ (auxDef_7050 C).aux_sym_2928 = C.genus) ∧
    ∀ C : _root_.aux_sym_5167.AuxNs2369 F, auxDef_7050 (auxDef_11575 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField aux_sym_5167.AuxNs5932 in
theorem model (G : MvPolynomial (Fin 2) aux_sym_4014) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve aux_sym_4014) (x y : C.field),
      Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.aux_sym_5167.AuxNs2369 aux_sym_4014) (x y : C.field),
      Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.aux_sym_2928 :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨auxDef_7050 C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨auxDef_11575 C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K aux_sym_7635 aux_sym_4725 i G H hd hδ hG => @h.1 d δ K aux_sym_7635 aux_sym_4725 i G H hd hδ ((h.2 _).2 hG)

end IntermediateFieldMvpolyNs55

end
