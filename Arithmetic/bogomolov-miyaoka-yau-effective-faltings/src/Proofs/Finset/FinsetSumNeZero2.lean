import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_ne_zero_lem_494 (hM : auxDef_6758) (hA : auxDef_4433) (P : aux_sym_9762 k F) {a b : F}
    (ha : a ≠ 0) (hb : P.aux_decl_218 (P.aux_sym_61 a + 1) b) : a + b ≠ 0 ∧ P.aux_sym_61 (a + b) = P.aux_sym_61 a := by
  have aux_sym_1561 : P.aux_decl_218 (P.aux_sym_61 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.aux_lem_27824 (by omega) hb)
  have aux_sym_8036 : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.aux_sym_285 hM] at h
      omega
  refine ⟨aux_sym_8036, le_antisymm ?_ ((P.aux_iff_lem_967 aux_sym_8036).mp aux_sym_1561)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.aux_decl_218 (P.aux_sym_61 a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.aux_sym_3675 hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem ne_of_finset_lem_3 (hU : finsetDef_314) (hM : auxDef_6758) (hA : auxDef_4433)
    (S : Finset (aux_sym_9762 k F)) (P : aux_sym_9762 k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.aux_decl_218 m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.aux_decl_218 m z := by
  obtain ⟨u, hu0, h_step_41377, h_step_31892⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have h_step_44034 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.aux_sym_61 u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.aux_sym_61 u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := aux_ne_zero_lem_494 hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.aux_lem_603 hM, P.aux_lem_108 hM hu0]; omega))
  rw [P.aux_lem_603 hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.aux_eq_lem_10546 hM (neg_ne_zero.mpr hw0) h1P.1, P.aux_sym_285 hM, h1P.2, P.aux_lem_108 hM hu0]
    push_cast at h_step_44034 ⊢
    omega
  · intro Q hQ hQP
    have h_step_40041 : ((m + 1 : ℕ) : ℤ) * Q.aux_sym_61 u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.aux_sym_61 u ≤ -1 by have := h_step_31892 Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have h_step_2384 := aux_ne_zero_lem_494 hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.aux_lem_603 hM, Q.aux_lem_108 hM hu0]; omega))
    rw [add_comm] at h_step_2384
    refine Or.inr ?_
    rw [Q.aux_eq_lem_10546 hM one_ne_zero h_step_2384.1, Q.aux_lem_603 hM, h_step_2384.2, Q.aux_lem_108 hM hu0]
    push_cast at h_step_40041 ⊢
    omega

theorem aux_lem_30078 : auxDef_2894 := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.aux_sym_61 (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.aux_sym_61 (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.aux_sym_61 (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.aux_sym_61 (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.aux_sym_61 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.aux_sym_61 (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.aux_sym_61 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.aux_sym_61 (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.aux_sym_61 (h Q) ≤ ((n P - P.aux_sym_61 (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z aux_sym_10234 hz2 using fun P (hP : P ∈ S) => ne_of_finset_lem_3 hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.sum_mem_of_finset_lem_38 hA S _ _ (fun Q hQ => ?_)
  have h_step_28206 : P.aux_decl_218 m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact aux_sym_10234 Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.aux_lem_27824 (hm P hP Q hQ) (P.aux_sym_1014 hM h_step_28206 (Or.inr le_rfl))

end aux_sym_5167.AuxNs6291
