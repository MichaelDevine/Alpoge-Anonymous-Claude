module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs5736

theorem aux_lem_15220 : (Set.ofPred Squarefree : Set ℕ).Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => (hp : Nat.Prime _).squarefree

theorem aux_eq_lem_4989 (n : ℕ) : auxDef_9466 (auxDef_8084 n) = auxDef_973 n := by
  have hinf := aux_lem_15220
  have hmono := Nat.nth_strictMono hinf
  have hlt : Nat.nth Squarefree n < Nat.nth Squarefree (n + 1) := hmono (Nat.lt_succ_self n)
  unfold auxDef_9466 auxDef_973 auxDef_8084
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]
    exact Nat.nth_mem_of_infinite hinf (n + 1)
  · have hmem : Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n ∈
        {g : ℕ | 1 ≤ g ∧ Squarefree (Nat.nth Squarefree n + g)} := by
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact Nat.nth_mem_of_infinite hinf (n + 1)
    apply le_csInf ⟨_, hmem⟩
    rintro g ⟨hg, hsq⟩
    by_contra hcon
    push Not at hcon
    have hk := Nat.nth_count hsq
    have h1 : Nat.nth Squarefree n < Nat.nth Squarefree (Nat.count Squarefree (Nat.nth Squarefree n + g)) := by
      rw [hk]; omega
    have h2 : Nat.nth Squarefree (Nat.count Squarefree (Nat.nth Squarefree n + g)) < Nat.nth Squarefree (n + 1) := by
      rw [hk]; omega
    rw [hmono.lt_iff_lt] at h1 h2
    omega

end AuxNs5736

open AuxNs5736 in
theorem aux_lem_5050 : AuxNs5736 := by
  intro A N
  have hinf := aux_lem_15220
  unfold finsetSumDef_153
  congr 1
  refine Finset.sum_nbij' (Nat.nth Squarefree) (Nat.count Squarefree) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    have hlt := Nat.nth_lt_of_lt_count hn
    have hsq := Nat.nth_mem_of_infinite hinf n
    have aux_sym_8036 : Nat.nth Squarefree n ≠ 0 := fun h => not_squarefree_zero (h ▸ hsq)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hsq⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact Finset.mem_range.2 (Nat.count_strict_mono hm.2 (by omega))
  · intro n _
    exact Nat.count_nth_of_infinite hinf n
  · intro m hm
    exact Nat.nth_count (Finset.mem_filter.1 hm).2
  · intro n _
    rw [← aux_eq_lem_4989]
    rfl

end aux_sym_5167.AuxNs3164
