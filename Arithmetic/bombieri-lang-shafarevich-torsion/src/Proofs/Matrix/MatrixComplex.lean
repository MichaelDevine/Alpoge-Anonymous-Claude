import Proofs.Measure.MeasureIntegrableIntegral
import Proofs.Derivation.DerivationMvpolyMatrixEq19
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701

theorem aux_lem_24595 : aux_decl_493 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51 := by
  intro sz sl n d
  obtain ⟨-, ⟨s, -, hs⟩, -, aux_sym_7426⟩ := sz n d
  have hom : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (F : aux_sym_7951 n), F.IsHomogeneous d → (subst g F).IsHomogeneous d := fun g F => (sl ℂ n d g 1 F).2.2.1
  have hs' := fun F h => (hs F h).1
  exact ⟨fun g Φ t₀ hg h => ⟨aux_sym_5345.aux_sym_5420 hs' hg h, h.2.mono fun t => hom _ _⟩, fun T l g g₀ Φ F hg h => ⟨hom _ _ h.1, h.2.1.mono fun t => hom _ _, aux_sym_5345.aux_decl_25 hs' hg h⟩,
    fun g Y Φ η t₀ h v => aux_sym_5345.aux_sym_1508 hs' g Y h v ((aux_sym_7426 Φ t₀ h).2.2 η v).1⟩

end aux_sym_4033.aux_sym_8701
