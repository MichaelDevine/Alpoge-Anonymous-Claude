import Statements.UniformMordellCount
import Proofs.MvPolynomial.MvpolyPolyMatrix48
import Proofs.Scheme.SchemeNumberFieldKaehler9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AuxNs2345

theorem aux_eq_lem_11606 :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.aux_sym_5167.AuxNs2369.submoduleDef_49 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.aux_sym_5167.AuxNs2369.aux_sym_391 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.aux_sym_5167.AuxNs2369.aux_sym_5398 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev auxDef_7050 {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.aux_sym_5167.AuxNs2369 F :=
  @_root_.aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev auxDef_11575 {F : Type} [Field F] (C : _root_.aux_sym_5167.AuxNs2369 F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, auxDef_11575 (auxDef_7050 C) = C ∧ (auxDef_7050 C).aux_sym_2928 = C.genus) ∧
    ∀ C : _root_.aux_sym_5167.AuxNs2369 F, auxDef_7050 (auxDef_11575 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.aux_sym_5167.AuxNs2369.UniformPointsInternal G :=
  ⟨fun h F aux_sym_7635 aux_sym_4725 C => @h F aux_sym_7635 aux_sym_4725 (auxDef_11575 C), fun h F aux_sym_7635 aux_sym_4725 C => @h F aux_sym_7635 aux_sym_4725 (auxDef_7050 C)⟩

end AuxNs2345

end
