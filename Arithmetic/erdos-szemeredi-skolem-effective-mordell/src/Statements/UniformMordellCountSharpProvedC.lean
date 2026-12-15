import Statements.UniformMordellCountSharp
import Proofs.MatrixLinear.SmoothCurveCardNcardEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs3176

theorem definitions_rfl_bridge :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic2.SmoothCurve.formsOn ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic2.SmoothCurve.constants_2 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic2.SmoothCurve.localRing :=
  ⟨rfl, rfl, rfl⟩

abbrev coreArithmeticDef_1484 {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.Arithmetic2.SmoothCurve F :=
  @_root_.Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev monoDef_18 {F : Type} [Field F] (C : _root_.Arithmetic2.SmoothCurve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, monoDef_18 (coreArithmeticDef_1484 C) = C ∧ (coreArithmeticDef_1484 C).genus = C.genus) ∧
    ∀ C : _root_.Arithmetic2.SmoothCurve F, coreArithmeticDef_1484 (monoDef_18 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.Arithmetic2.SmoothCurve.UniformPoints G :=
  ⟨fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (monoDef_18 C), fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_1484 C)⟩

theorem statement_type_bridge : UniformMordellCountSharp.Count ↔ (type_of% @_root_.Arithmetic2.SmoothCurve.matrix_linear_eq_lem_2580) :=
  points _

theorem conjecture_proved_entry : UniformMordellCountSharp.Count := statement_type_bridge.mpr _root_.Arithmetic2.SmoothCurve.matrix_linear_eq_lem_2580

end CoreArithmeticNs3176

end
