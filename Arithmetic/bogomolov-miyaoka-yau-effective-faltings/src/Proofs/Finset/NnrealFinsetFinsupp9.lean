import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_15191 : auxDef_1940 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_10448 := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases aux_sym_3731 : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [aux_sym_3731] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have aux_sym_2778 : M.par (S.aux_sym_2786 β) ∈ M.ring hC β := by
    have := (hM.par (S.aux_sym_2786 β)).1
    rwa [M.aux_lem_29337] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.aux_sym_2786 β).1).1 _ aux_sym_2778.2.2 fun l hl => by
    have := (hM.par (S.aux_sym_2786 β)).2.1
    by_cases aux_sym_7933 : l = 0
    · simp [hl, aux_sym_7933, aux_sym_9762.aux_sym_210] at this
    · simp [hl, hC.fld_124 _ _ _ l aux_sym_7933] at this).1
  have aux_sym_797 : M.par β = d • (M.par (S.aux_sym_2786 β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.aux_sym_356]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.aux_sym_2786 β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.aux_sym_2786 β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.aux_sym_2786 β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, aux_sym_797, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.aux_eq_lem_3950, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have aux_sym_2616 : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have aux_sym_9157 : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have aux_sym_3991 : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.aux_sym_2786 β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (aux_sym_10448 _ (aux_sym_9157 ▸ aux_sym_2616 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      aux_sym_10448 _ (aux_sym_3991 k hk ▸ aux_sym_2616 _) _ (pow_mem aux_sym_2778 _))) hu.aux_lem_8092, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => aux_sym_10448 _ (c1 k).1 _ (pow_mem x1 _)) hu.aux_lem_8092, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ aux_sym_3731, mul_smul_comm, ← pow_succ', add_comm]

end aux_sym_5167.AuxNs6225.Loc
