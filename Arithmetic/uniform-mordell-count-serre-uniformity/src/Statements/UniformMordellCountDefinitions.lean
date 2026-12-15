import Statements.UniformMordellCount
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
import Proofs.SchemesCurves.Arithmetic2FormsOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs1332

theorem definitions_rfl_bridge :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic2.V.EffectiveForm.jump ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic2.SmoothCurve.formsOn ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic2.SmoothCurve.constants_2 ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic2.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev coreArithmeticDef_1484 {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.Arithmetic2.SmoothCurve F :=
  @_root_.Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev monoDef_18 {F : Type} [Field F] (C : _root_.Arithmetic2.SmoothCurve F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, monoDef_18 (coreArithmeticDef_1484 C) = C ∧ (coreArithmeticDef_1484 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic2.SmoothCurve F, coreArithmeticDef_1484 (monoDef_18 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.Arithmetic2.SmoothCurve.UniformPoints G :=
  ⟨fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (monoDef_18 C), fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_1484 C)⟩

end CoreArithmeticNs1332

end
