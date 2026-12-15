import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart4

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem core_arithmetic_eq_lem_19332 {β : ℕ → ℕ} (frames : IsSchemesCurvesExistsPred94) (h : IsComputableExistsPred26 β) : CoreArithmeticNs150 β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.core_arithmetic_prop_lem_2340 hχ hE (Nat.factorial_ne_zero _) inv

end CoreArithmeticNs2522
