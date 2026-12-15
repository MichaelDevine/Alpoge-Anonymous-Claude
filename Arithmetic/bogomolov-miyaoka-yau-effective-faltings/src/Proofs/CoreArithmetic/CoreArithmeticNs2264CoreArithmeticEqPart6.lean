import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1480 : IsMatrixLinearEqPred1672 := by
  intro hS hK hP h_eq_hyp_9522 hB hL hW L _ S G e ζ lam D h_eq_hyp_6070 h_step_hyp_23802
  obtain ⟨-, -, -, h_norm_le_hyp_172, h_step_hyp_22738, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.coreArithmeticDef_324, S.log_eventually_lem_8 (S.log_eventually_lem_8 β) = β ∧ S.log_eventually_lem_8 β ∈ S.coreArithmeticDef_324 := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_hyp_22738 D.val_fld_652 β hn).2 hβ
    ⟨(h_norm_le_hyp_172 β hn h.1).2.2.1, h.2⟩
  have h_ne_zero_hyp_608 : ∀ β, 0 ≤ coeffAbsSumDef S e lam β := fun β => by unfold coeffAbsSumDef; positivity
  have h_eq_hyp_3108 := fun p => hW L S (coeffAbsSumDef S e lam) p D.val_fld_652 fun β hβ =>
    ⟨h_ne_zero_hyp_608 β, by unfold coeffAbsSumDef; rw [(hf β hβ).1, add_comm]⟩
  have h_ne_zero_hyp_1368 : 0 ≤ G.A e ζ := by
    unfold MatrixLinearNs34.A submoduleSumSubmoduleDef
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨h_eq_hyp_3108 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, matrix_linear_mem_of_mvpoly_poly_lem_134, core_arithmetic_mem_lem_188⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.ConvexMeasureConeNs2 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (matrix_linear_mem_of_mvpoly_poly_lem_134 i h.1 h.2)
  have sh := h_eq_hyp_9522 L S G e ζ lam D
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := hL L S D.val_fld_652 D.conn
  by_cases core_arithmetic_eq_lem_7230 : ∃ i, ¬G.ConvexMeasureConeNs2 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.ConvexMeasureConeNs2 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.ConvexMeasureConeNs2 i} hsome core_arithmetic_eq_lem_7230
      have coeff_ne_zero_of_val_lem : (S.log_eventually_lem_8 β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact h_eq_hyp_3108 _ (.inr (.inr (.inl ⟨β, hβ, .inl coeff_ne_zero_of_val_lem, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact h_eq_hyp_3108 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', coeff_ne_zero_of_val_lem, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := h_eq_hyp_6070.trans (core_arithmetic_le_lem_2090 5000 hd (le_trans (by norm_num) h_eq_hyp_6070))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.coreArithmeticDef_324.card := by exact_mod_cast hc
      have hsub : G.IsSumEqZeroPred6 ⊆ S.coreArithmeticDef_324 := filter_subset _ _
      have hcard : ((S.coreArithmeticDef_324 \ G.IsSumEqZeroPred6).card : ℝ) + G.IsSumEqZeroPred6.card = S.coreArithmeticDef_324.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have h_nat_deg_hyp_74 : ∀ β ∈ S.coreArithmeticDef_324 \ G.IsSumEqZeroPred6, 1 / 10 ^ 11 ≤ coeffAbsSumDef S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ h_nat_deg_hyp_74).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => h_ne_zero_hyp_608 β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.coreArithmeticDef_324 \ G.IsSumEqZeroPred6).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨h_eq_hyp_3108 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, h_nat_deg_hyp_74 β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.ConvexMeasureConeNs2 i := fun i hi => by_contra fun h => core_arithmetic_eq_lem_7230 ⟨i, h, hi⟩
    have hn : S.convexMeasureDef_14 ≠ ∅ := fun h => h_step_hyp_23802.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (sqrtNormIntegralDef h i))
    obtain ⟨β, hβ, h⟩ := core_arithmetic_le_lem_1308 hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨h_eq_hyp_3108 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
