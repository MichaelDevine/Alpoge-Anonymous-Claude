import Statements.EffectiveShafarevich
import Proofs.ArtinGalois.SmoothCurveSmallModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace CoreArithmeticNs3260

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.Arithmetic2.SmoothCurve F :=
  @_root_.Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev supp_sum_mem_of_mvpoly_poly_lem_10 {F : Type} [Field F] (C : _root_.Arithmetic2.SmoothCurve F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, supp_sum_mem_of_mvpoly_poly_lem_10 (toC C) = C) ∧
    ∀ C : _root_.Arithmetic2.SmoothCurve F, toC (supp_sum_mem_of_mvpoly_poly_lem_10 C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_rfl_bridge :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.Arithmetic2.CurveReduction.HasPlaneModel ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.Arithmetic2.CurveReduction.conductorSize ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic2.SmoothCurve.formsOn ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic2.SmoothCurve.constants_2 ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic2.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.Arithmetic2.SmoothCurve.SmallModel A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (supp_sum_mem_of_mvpoly_poly_lem_10 C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.Arithmetic2.SmoothCurve.SmallModel (fun b => ack 28 (b + 5)) := small _

end CoreArithmeticNs3260
end
