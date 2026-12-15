import Statements.EffectiveMordell
import Proofs.PolynomialRings.CurveHeightsZetaLseriesNs
import Proofs.SchemesCurves.Arithmetic2FormsOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinGaloisNs2652

theorem definitions_rfl_bridge :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.Arithmetic2.PlaneModel.AlgebraicNumbers ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.Arithmetic2.PlaneModel.Place ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic2.PlaneModel.Genus ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic2.PlaneModel.HasLargeHeight ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.Arithmetic2.CurveHeights.Plane ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic2.SmoothCurve.formsOn ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic2.SmoothCurve.constants_2 ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic2.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev coreArithmeticDef_1484 {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.Arithmetic2.SmoothCurve F :=
  @_root_.Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev monoDef_18 {F : Type} [Field F] (C : _root_.Arithmetic2.SmoothCurve F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, monoDef_18 (coreArithmeticDef_1484 C) = C ∧ (coreArithmeticDef_1484 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic2.SmoothCurve F, coreArithmeticDef_1484 (monoDef_18 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField Arithmetic2.PlaneModel in
theorem model (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.Arithmetic2.SmoothCurve AlgebraicNumbers) (x y : C.field),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨coreArithmeticDef_1484 C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨monoDef_18 C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 i G H hd hδ hG => @h.1 d δ K core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 i G H hd hδ ((h.2 _).2 hG)

end ArtinGaloisNs2652

end
