import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_11744 : IsMatrixLinearEqPred226 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrix_linear_le_lem_2338 := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases core_arithmetic_ne_zero_lem_264 : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [core_arithmetic_ne_zero_lem_264] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have core_arithmetic_le_lem_1694 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.ring hC β := by
    have := (hM.par (S.matrix_linear_eq_lem_3368 β)).1
    rwa [M.artin_galois_iff_lem_772] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.matrix_linear_eq_lem_3368 β).1).1 _ core_arithmetic_le_lem_1694.2.2 fun l hl => by
    have := (hM.par (S.matrix_linear_eq_lem_3368 β)).2.1
    by_cases convexMeasureDef_642 : l = 0
    · simp [hl, convexMeasureDef_642, Place.artin_galois_eq_zero_lem_4] at this
    · simp [hl, hC.val_fld_270 _ _ _ l convexMeasureDef_642] at this).1
  have idealDef_14 : M.par β = d • (M.par (S.matrix_linear_eq_lem_3368 β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.matrix_linear_ne_zero_lem_18]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.matrix_linear_eq_lem_3368 β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.matrix_linear_eq_lem_3368 β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.matrix_linear_eq_lem_3368 β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, idealDef_14, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.combinatorics_graph_mem_lem_92, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have linear_recurrence_eq_lem_228 : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have linear_recurrence_eq_lem_836 : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have linear_recurrence_eq_lem_360 : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.matrix_linear_eq_lem_3368 β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (matrix_linear_le_lem_2338 _ (linear_recurrence_eq_lem_836 ▸ linear_recurrence_eq_lem_228 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      matrix_linear_le_lem_2338 _ (linear_recurrence_eq_lem_360 k hk ▸ linear_recurrence_eq_lem_228 _) _ (pow_mem core_arithmetic_le_lem_1694 _))) hu.core_arithmetic_iff_lem_306, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => matrix_linear_le_lem_2338 _ (c1 k).1 _ (pow_mem x1 _)) hu.core_arithmetic_iff_lem_306, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ core_arithmetic_ne_zero_lem_264, mul_smul_comm, ← pow_succ', add_comm]

end Arithmetic2.Parshin.Loc
