module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq16

@[expose] public section

namespace AuxNs3019.AuxNs4487

open IntermediateField

theorem aux_lem_26496 : kaehlerDef_6 := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := AuxNs3019.AuxNs6255.AuxNs6018.AuxNs390.derivation_kaehler_eq_of_intermediate_field_lem k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end AuxNs3019.AuxNs4487
