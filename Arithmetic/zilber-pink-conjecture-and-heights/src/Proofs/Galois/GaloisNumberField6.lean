module

public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq19
public import Proofs.Galois.GaloisIntermediateFieldNumberField44

@[expose] public section

namespace aux_sym_9833

open NumberField

theorem of_galois_number_field_lem_5
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      AuxNs2067 (idealAlgHomPrimeDef L) (primeDef_167 L) δ) :
    numberFieldDef_166 := by
  intro K _ _
  obtain ⟨L, _, _, _, K', ⟨e⟩⟩ := galois_intermediate_field_of_number_field_lem K
  have hK' := of_galois_intermediate_field_lem L K' (h L)
  unfold numberFieldComplexDerivDef_6 at hK' ⊢
  rwa [eq_of_number_field_ring_hom_lem_3 e]

end aux_sym_9833
