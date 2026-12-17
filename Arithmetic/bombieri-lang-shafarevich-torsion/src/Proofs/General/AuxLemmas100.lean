import Proofs.NumberField.NumberFieldMatrixDetEq4

namespace AuxNs4304

open SchemeGaloisNs

theorem aux_lem_25095 {β : ℕ → ℕ} (frames : numberFieldRingHomComplexDef_13) (h : computableDef_25 β) : AuxNs295 β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.aux_lem_19667 hχ hE (Nat.factorial_ne_zero _) inv

end AuxNs4304
