module
public import Proofs.NumberField.NumberFieldMatrixSubmoduleNeZero2
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq14
public import Proofs.NumberField.NumberFieldNormEnnrealEq2
public import Proofs.NumberField.NumberFieldMatrixRingHomLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

theorem aux_lem_7744 (aux_sym_8921 : ∀ A : aux_sym_279, Nonempty (AuxNs273 A)) : galoisNumberFieldMatrixDef_2 := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨aux_sym_6979⟩ := AuxNs3692.aux_nonempty_lem L b A
  obtain ⟨deg⟩ := aux_sym_8921 A
  refine ⟨b, hb, aux_sym_6979, fun S hS => aux_sym_6979.aux_sym_10175 S hS, fun U hU => aux_sym_6979.aux_sym_11001 U hU,
    fun S ε hε => aux_sym_6979.aux_lem_168 S ε hε, fun ℓ _ _ _ S a ha => aux_sym_6979.norm_ennreal_eq_lem_3 ω hb deg ℓ S a ha,
    fun P _ ι => aux_sym_6979.matrix_le_of_ring_hom_lem ω hb P ι⟩

end aux_sym_9833.Field
