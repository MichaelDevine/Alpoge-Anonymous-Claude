import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly72

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_4157 NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_5167.AuxNs890.aux_sym_7242

theorem aux_lem_30627 : auxDef_2785 := by
  intro G sum s n r X x h₀ hx top hτ aux_sym_9871 E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := aux_sym_6047.aux_lem_20244 h₀ hx top hT' aux_sym_9871
  have h := sum s (X.aux_sym_163 x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', auxDef_4561] using hf)
  simp only [aux_sym_6047.aux_eq_lem_4955, hT', aux_lem_503, aux_lem_23262, aux_eq_lem_4935, aux_lem_611, aux_eq_lem_13793, auxDef_4561] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end aux_sym_5167.aux_sym_7962.Cone
