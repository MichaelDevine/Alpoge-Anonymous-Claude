module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

private lemma aux_eq_lem_10369 (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    recStep_2 (N + 1) c v j.succ = recStep_2 N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold recStep_2
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma aux_lem_25190 (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (recStep_2 (N + 1) c)^[k] u0 j.succ =
      (recStep_2 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h_step_55675 : (recStep_2 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (recStep_2 (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [h_step_55675]
    exact aux_eq_lem_10369 N c _ hc j

theorem aux_lem_31782 : auxDef_4729 := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [recSeq_2, Function.iterate_succ_apply', recStep_2, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have h_step_47541 : 0 < n + 1 := by omega
    rw [recSeq_2, recSeq_2, dite_eq_left hpos, dite_eq_left h_step_47541, Function.iterate_succ_apply',
      ← aux_lem_25190 (n + 1) c u0 hc k ⟨0, h_step_47541⟩]
    unfold recStep_2
    split_ifs with h
    · rfl
    · simp at h

end aux_sym_5167.AuxNs191.AuxNs380
