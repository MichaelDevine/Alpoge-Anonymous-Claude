import Statements.EffectiveShafarevich
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation21

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace AuxNs5560

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.aux_sym_5167.AuxNs2369 F :=
  @_root_.aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev aux_decl_883 {F : Type} [Field F] (C : _root_.aux_sym_5167.AuxNs2369 F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, aux_decl_883 (toC C) = C) ∧
    ∀ C : _root_.aux_sym_5167.AuxNs2369 F, toC (aux_decl_883 C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem aux_eq_lem_11606 :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.aux_sym_5167.aux_sym_3096.AuxNs5508 ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.aux_sym_5167.aux_sym_3096.conductorSize_2 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.aux_sym_5167.AuxNs2369.submoduleDef_49 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.aux_sym_5167.AuxNs2369.aux_sym_391 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.aux_sym_5167.AuxNs2369.aux_sym_5398 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.aux_sym_5167.AuxNs2369.AuxNs68 A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (aux_decl_883 C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.aux_sym_5167.AuxNs2369.AuxNs68 (fun b => ack 28 (b + 5)) := small _

end AuxNs5560
end
