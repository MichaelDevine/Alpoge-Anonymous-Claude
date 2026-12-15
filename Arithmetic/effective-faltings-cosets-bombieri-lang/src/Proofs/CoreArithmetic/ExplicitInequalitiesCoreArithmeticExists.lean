module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart2

public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_exists_lem_112 : IsCoreArithmeticEqPred2606 := by
  intro h_step_hyp_57742 m hm
  obtain ⟨i, hi, core_arithmetic_eq_of_has_deriv_lem, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (h_step_hyp_57742 m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold IsAbsLePred136
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans core_arithmetic_eq_of_has_deriv_lem⟩

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
