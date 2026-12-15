module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CoreArithmeticNs3524

theorem abs_le_lem_344 (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem core_arithmetic_le_lem_294 (m : ℕ) : 1 ≤ IsAbsLePred136 m ∧ Squarefree (m + IsAbsLePred136 m) :=
  Nat.sInf_mem (abs_le_lem_344 m)

end CoreArithmeticNs3524

open CoreArithmeticNs3524 in
theorem core_arithmetic_le_lem_1228 : CoreArithmeticNs3524 := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(core_arithmetic_le_lem_294 m).2, fun i hi hig hsq => ?_⟩
    have hle : IsAbsLePred136 m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (core_arithmetic_le_lem_294 m).1 hlt (core_arithmetic_le_lem_294 m).2

end Arithmetic2.CoreArithmeticNs1844
