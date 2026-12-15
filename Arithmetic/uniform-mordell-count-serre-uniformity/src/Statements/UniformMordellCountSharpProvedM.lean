import Statements.UniformMordellCountSharp
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart19

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace CoreArithmeticNs738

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

theorem IsCombinatoricsGraphIffPred16 :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.Corollaries.Curves.DegreeLe ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.Corollaries.Curves.height_2 ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.Arithmetic2.CurveBounds.strongBound :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem convex_measure_eq_lem_1852 {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.Corollaries.Curves.IsModel G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.Arithmetic2.SmoothCurve.UniformModel G :=
  ⟨fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C hg hc =>
    (@h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (monoDef_18 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (convex_measure_eq_lem_1852 P t y).mp c.1, c.2⟩,
   fun h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C hg hc =>
    (@h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_1484 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (convex_measure_eq_lem_1852 P t y).mpr c.1, c.2⟩⟩

theorem statement_type_bridge : UniformMordellCountSharp.Model ↔ (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_22286) := by
  unfold UniformMordellCountSharp.Model
  rw [IsCombinatoricsGraphIffPred16.2.2.2]
  exact model _

theorem conjecture_proved_entry : UniformMordellCountSharp.Model := statement_type_bridge.mpr _root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_22286

end CoreArithmeticNs738

end
