module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

theorem core_arithmetic_eq_lem_2028 : IsCoreArithmeticLePred506 := by
  intro m t hm h_step_hyp_57742
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := h_step_hyp_57742 (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end Arithmetic2.CoreArithmeticNs1844
