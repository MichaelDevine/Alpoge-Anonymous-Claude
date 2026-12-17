import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.NumberField.NumberFieldMatrixTraceNeZero
set_option autoImplicit false

namespace aux_sym_4033
theorem aux_lem_18307 : AuxNs143 → auxDef_13547 := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (NumberFieldMatrixNs6.aux_sym_5846 K g).1
  obtain ⟨b, hb⟩ := hc _ (NumberFieldMatrixNs6.M K g) _ ((NumberFieldMatrixNs6.Q K g).comp (NumberFieldMatrixNs6.M K g).subtype.toAddMonoidHom) rfl (NumberFieldMatrixNs6.aux_sym_5846 K g).2.2
  exact NumberFieldMatrixNs6.fin K g c l b hb
end aux_sym_4033
