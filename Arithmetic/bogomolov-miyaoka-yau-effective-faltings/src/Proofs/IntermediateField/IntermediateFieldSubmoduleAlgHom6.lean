import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.Finsupp.AlgHomFinsuppNonempty

namespace aux_sym_5167.AuxNs6291

open scoped Classical

theorem aux_lem_789 : auxDef_12728 := by
  intro h_step_10213 h_step_41128 h_step_6363 h_step_49761 hI h_step_3639 aux_sym_5944 hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : AuxNs84 k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have h_step_41980 : E.aux_sym_377 = 0 := by rw [hE, AuxNs84.aux_lem_22815, AuxNs84.finsupp_eq_lem_38, AuxNs84.finsupp_eq_lem_38]; ring
  have hl := h_step_6363 k F E (by rw [h_step_41980, hg]; norm_num)
  rw [h_step_41980, hg] at hl
  have aux_sym_8036 : aux_sym_2217 k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  rw [hI k F] at hxE
  have aux_sym_1561 : ∀ R : aux_sym_9762 k F, -(E R) ≤ R.aux_sym_61 x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : aux_sym_9762 k F, (aux_decl_448 k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (aux_decl_448 k x + E) R := by
      intro R; rw [Finsupp.add_apply, aux_sym_171 aux_sym_5944 hx0]; have := aux_sym_1561 R; omega
    have hsum : (aux_decl_448 k x + E).aux_sym_377 = 0 := by rw [AuxNs84.aux_lem_25787, h_step_3639 k F x hx0, h_step_41980]; ring
    intro R
    by_contra h_step_12408
    have hmem : R ∈ (aux_decl_448 k x + E).support := Finsupp.mem_support_iff.mpr h_step_12408
    unfold AuxNs84.aux_sym_377 Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact h_step_12408 this
  have h_step_14674 : ∀ R : aux_sym_9762 k F, R.aux_sym_61 x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, aux_sym_171 aux_sym_5944 hx0] at this; omega
  have h_step_11403 : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have h_step_4984 : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have h_step_6700 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.aux_sym_61 x = 1 := by rw [h_step_14674, h_step_11403]; norm_num
  have hxQ : Q.aux_sym_61 x = -1 := by rw [h_step_14674, h_step_4984]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [h_step_14674, h_step_6700 R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, h_step_52772⟩ := h_step_49761 k F x hnc
  have h_step_39530 : aux_decl_448 k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [aux_sym_171 aux_sym_5944 hx0, h_step_14674, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (aux_decl_448 k x).aux_sym_5160 = 1 := by
    rw [h_step_39530]
    unfold AuxNs84.aux_sym_5160
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at h_step_52772
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast h_step_52772.symm)

end aux_sym_5167.AuxNs6291
