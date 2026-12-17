import Statements.UniformMordellCountSharp
import Proofs.General.AuxLemmas1265

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountSharpProofM

theorem aux_eq_lem_11606 :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.aux_sym_5167.AuxNs2369.submoduleDef_49 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.aux_sym_5167.AuxNs2369.aux_sym_391 ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.aux_sym_5167.AuxNs2369.aux_sym_5398 :=
  ⟨rfl, rfl, rfl⟩

abbrev auxDef_7050 {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.aux_sym_5167.AuxNs2369 F :=
  @_root_.aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev auxDef_11575 {F : Type} [Field F] (C : _root_.aux_sym_5167.AuxNs2369 F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, auxDef_11575 (auxDef_7050 C) = C ∧ (auxDef_7050 C).aux_sym_2928 = C.genus) ∧
    ∀ C : _root_.aux_sym_5167.AuxNs2369 F, auxDef_7050 (auxDef_11575 C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.aux_sym_5167.AuxNs2369.UniformPointsInternal G :=
  ⟨fun h F aux_sym_7635 aux_sym_4725 C => @h F aux_sym_7635 aux_sym_4725 (auxDef_11575 C), fun h F aux_sym_7635 aux_sym_4725 C => @h F aux_sym_7635 aux_sym_4725 (auxDef_7050 C)⟩

theorem aux_sym_4681 :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.AuxNs3019.AuxNs6255.auxDef_682 ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.AuxNs3019.AuxNs6255.aux_decl_136 ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.aux_sym_5167.CurveBoundsInternal.strongBoundInternal :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem aux_lem_7770 {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.AuxNs3019.AuxNs6255.AuxNs6188 G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.aux_sym_5167.AuxNs2369.UniformModelInternal G :=
  ⟨fun h F aux_sym_7635 aux_sym_4725 C hg hc =>
    (@h F aux_sym_7635 aux_sym_4725 (auxDef_11575 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (aux_lem_7770 P t y).mp c.1, c.2⟩,
   fun h F aux_sym_7635 aux_sym_4725 C hg hc =>
    (@h F aux_sym_7635 aux_sym_4725 (auxDef_7050 C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (aux_lem_7770 P t y).mpr c.1, c.2⟩⟩

theorem aux_sym_1626 : UniformMordellCountSharp.Model ↔ (type_of% @_root_.aux_sym_5167.AuxNs2369.uniformModel_bound) := by
  unfold UniformMordellCountSharp.Model
  rw [aux_sym_4681.2.2.2]
  exact model _

theorem aux_sym_8590 : UniformMordellCountSharp.Model := aux_sym_1626.mpr _root_.aux_sym_5167.AuxNs2369.uniformModel_bound

end UniformMordellCountSharpProofM

end
