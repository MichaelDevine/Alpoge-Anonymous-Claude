import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe20
import Proofs.NumberField.NumberFieldPolyFinrank30

namespace aux_sym_5167.AuxNs2095
open AuxNs3019

theorem aux_sym_10853 : AuxNs3655 := AuxNs391.finrank_alg_hom_le_of_number_field_lem

theorem aux_sym_100 : AuxNs385 := fun _ _ _ N h7 h_step_21241 c x p => AuxNs391.finrank_log_le_lem_22 N h7 h_step_21241 c x p

theorem low : AuxNs1402 := fun k L _ _ _ _ _ h g => AuxNs391.aux_lem_7587 k L h g (AuxNs1603.aux_sym_6425.aux_sym_9495 h)

theorem aux_sym_3110 : AuxNs899.AuxNs1254 :=
  AuxNs391.aux_lem_32642 (AuxNs6255.aux_lem_19241 AuxNs6255.aux_lem_5960 AuxNs6255.aux_decl_175 (AuxNs6255.aux_lem_28119 AuxNs6255.aux_decl_175)).1

theorem aux_lem_24250 : auxDef_3014 := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := AuxNs6255.aux_lem_5960 k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := AuxNs6255.aux_lem_28119 AuxNs6255.aux_decl_175 k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end aux_sym_5167.AuxNs2095
