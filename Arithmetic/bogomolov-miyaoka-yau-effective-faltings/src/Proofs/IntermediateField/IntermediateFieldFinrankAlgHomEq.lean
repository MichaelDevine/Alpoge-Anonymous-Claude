import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IntermediateFieldFinrankNs5

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem aux_eq_lem_5905 {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem aux_lem_13188 (aux_sym_5944 : auxDef_9554) [AuxNs699 k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : aux_sym_9762 k F => max 0 (-P.aux_sym_61 x)).Finite :=
  (aux_sym_5944 k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem aux_eq_lem_13449 (aux_sym_5944 : auxDef_9554) [AuxNs699 k F] {x : F} (hx : x ≠ 0) :
    (aux_decl_448 k x).aux_sym_5160 = ∑ P ∈ (aux_sym_5944 k F x hx).toFinset, max 0 (-P.aux_sym_61 x) := by
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ (s := (aux_sym_5944 k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [aux_sym_171 aux_sym_5944 hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, aux_sym_171 aux_sym_5944 hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem sum_eq_lem_24 (aux_sym_5944 : auxDef_9554) [AuxNs699 k F] {x : F} (hx : x ≠ 0) :
    (auxDef_12060 k x).aux_sym_377 = ∑ P ∈ (aux_sym_5944 k F x hx).toFinset, max 0 (-P.aux_sym_61 x) := by
  have hsupp := aux_lem_13188 (k := k) aux_sym_5944 hx
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_of_support_subset _ (s := (aux_sym_5944 k F x hx).toFinset)]
  · unfold auxDef_12060
    exact Finset.sum_congr rfl fun P _ => by rw [AuxNs84.aux_eq_lem_7444 _ hsupp]
  · intro P hP
    unfold auxDef_12060 at hP
    rw [Finsupp.mem_support_iff, AuxNs84.aux_eq_lem_7444 _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem aux_le_lem_2693 (aux_sym_5944 : auxDef_9554) [AuxNs699 k F] {x : F} (hx : x ≠ 0) :
    0 ≤ auxDef_12060 k x := by
  have hsupp := aux_lem_13188 (k := k) aux_sym_5944 hx
  intro P
  unfold auxDef_12060
  rw [AuxNs84.aux_eq_lem_7444 _ hsupp]
  simp

end IntermediateFieldFinrankNs5

open IntermediateFieldFinrankNs5 in
theorem aux_lem_19311 : auxDef_1811 := by
  intro hPL h_step_50309 _ h_step_8232 h_step_23429 aux_sym_5944 hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := h_step_23429 k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (aux_sym_5944 k F x hx0).toFinset, max 0 (-P.aux_sym_61 x) with hd
  rw [aux_eq_lem_13449 aux_sym_5944 hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := h_step_50309 k F x⁻¹ (aux_sym_5944 k F x hx0).toFinset hinv
    rw [aux_eq_lem_5905] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.aux_eq_lem_15486 hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (aux_sym_2217 k (0 : AuxNs84 k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : AuxNs84 k F) ≤ (r : ℤ) • auxDef_12060 k x :=
        smul_nonneg (by positivity) (aux_le_lem_2693 aux_sym_5944 hx0)
      have h := h_step_8232 k F 0 _ hle
      rw [sub_zero, AuxNs84.aux_lem_9692, sum_eq_lem_24 aux_sym_5944 hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end aux_sym_5167.AuxNs6291
