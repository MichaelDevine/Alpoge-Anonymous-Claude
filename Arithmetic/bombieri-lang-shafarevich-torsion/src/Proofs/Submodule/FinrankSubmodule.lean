import Proofs.General.AuxDefs22

set_option autoImplicit false
open Module

namespace aux_sym_7646.K

theorem aux_lem_3885 : submoduleDef := by
  intro E V _ _ _ _ δ aux_sym_2926 aux_sym_10448
  classical
  obtain ⟨M, hM⟩ : ∃ M, IsLUB (Set.range δ) M := Real.exists_isLUB ⟨_, ⊥, rfl⟩ aux_sym_2926
  have le : ∀ U, δ U ≤ M := fun U => hM.1 ⟨U, rfl⟩
  let P : ℕ → Prop := fun s => ∀ ε > 0, ∃ U : Submodule E V, s ≤ finrank E U ∧ M < δ U + ε
  have P0 : P 0 := fun ε e0 => by
    obtain ⟨_, ⟨U, rfl⟩, h, -⟩ := hM.exists_between (sub_lt_self M e0)
    exact ⟨U, Nat.zero_le _, by linarith⟩
  have Ps : P (Nat.findGreatest P (finrank E V)) := Nat.findGreatest_spec (Nat.zero_le _) P0
  have aux_sym_4373 : ¬ P (Nat.findGreatest P (finrank E V) + 1) := fun h => by
    obtain ⟨U, a, -⟩ := h 1 one_pos
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (a.trans U.finrank_le) h
  generalize Nat.findGreatest P (finrank E V) = s at Ps aux_sym_4373
  simp only [P, not_forall, not_exists, not_and, not_lt] at aux_sym_4373
  obtain ⟨ε, e0, aux_sym_10411⟩ := aux_sym_4373
  obtain ⟨N, aux_sym_1581, hN⟩ := Ps (ε / 3) (by positivity)
  have out : ∀ U, ¬ U ≤ N → δ U + δ N + ε ≤ M + M := fun U h => by
    have := aux_sym_10411 (U ⊔ N) (aux_sym_1581.trans_lt (Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 h)))
    linarith [aux_sym_10448 U N, le (U ⊓ N)]
  have top : M ≤ δ N := le_of_forall_pos_lt_add fun η h0 => by
    obtain ⟨U, sU, hU⟩ := Ps (min η (ε / 3)) (by positivity)
    have a : U ≤ N := by_contra fun h => by linarith [out U h, min_le_right η (ε / 3)]
    have b : finrank E N ≤ s := by_contra fun h => by linarith [aux_sym_10411 N (not_le.1 h)]
    rw [← Submodule.eq_of_le_of_finrank_le a (b.trans sU)]
    linarith [min_le_left η (ε / 3)]
  exact ⟨N, ε, e0, fun U => ⟨(le U).trans top, fun h => by linarith [out U h]⟩⟩

end aux_sym_7646.K
