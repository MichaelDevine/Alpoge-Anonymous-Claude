import Proofs.Computability.Computable50
import Proofs.NumberField.NumberFieldFinrankRingHom3
import Proofs.Scheme.SchemeLocalRingRingHomEq

namespace AuxNs4304

theorem AuxNs3176.of_computable_lem_26 {β : ℕ → ℕ} (h : AuxNs3176 β) (hβ : Computable β) : numberFieldFinrankComputableDef_7 β :=
  of_computable_lem_13 hβ aux_lem_23764 aux_lem_28313 (aux_lem_25095 aux_lem_23764 (h.of_computable_lem_2 hβ))
    (of_computable_lem_61 hβ (h.aux_sym_4143 hβ))

theorem aux_lem_22309 (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) : numberFieldFinrankComputableDef_7 fun _ => b :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  (aux_lem_10568 h level b).of_computable_lem_26 (.const b)

theorem aux_lem_11456 : auxDef_3684 :=
  ⟨fun h => aux_lem_22309 (.inl h), fun h => (aux_lem_3599 h).of_computable_lem_26 .id,
    fun _ _ _ _ c c' _ h => aux_lem_10412 c c' h⟩

end AuxNs4304
