import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_19982 : IsMatrixLinearEqPred150 := by
  intro hS L _ S l p val_fld_652 hl h
  obtain ⟨hd, -, -, h_norm_le_hyp_172, h_step_hyp_22738, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.coreArithmeticDef_324, β ∈ S.convexMeasureDef_14 := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.coreArithmeticDef_324, (1 : ℝ) ≤ S.d β.1 := fun β h => by exact_mod_cast (mem_filter.1 h).2
  have hfe := fun β h => ((h_step_hyp_22738 val_fld_652 β (hn β h)).2 h).2
  have ne := fun β h => (h_norm_le_hyp_172 β (hn β h) ((h_step_hyp_22738 val_fld_652 β (hn β h)).2 h).1).2.1
  have d0 : ∀ i, (0 : ℝ) ≤ S.d i := fun i => by exact_mod_cast (val_fld_652.1 i).1
  have gen : ∀ s ⊆ S.coreArithmeticDef_324, ∀ τ : S.CoreArithmeticNs3758 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
      (∀ i, ∑ β ∈ s, (if β.1 = i then τ β else 0) ≤ S.d i) → p ≤ ∑ β ∈ s, (2 * τ β - τ β ^ 2) * l β / 2 → MatrixLinearNs2872 S l p :=
    fun s hs τ h1 h2 h3 => .inl ⟨fun β => if β ∈ s then τ β else 0, fun β => by
      dsimp only
      split_ifs
      · exact h1 β
      · simp, fun i => by
      rw [sum_filter, ← sum_subset hs fun β _ h => by simp [h]]
      exact (sum_congr rfl fun β h => by rw [if_pos h]).trans_le (h2 i), by
      rw [← sum_subset hs fun β _ h => by simp [h]]
      exact h3.trans_eq (sum_congr rfl fun β h => by simp only [if_pos h])⟩
  rcases h with h | h | ⟨β, a, b, c⟩ | ⟨β, a, γ, a', b, c, c', h⟩
  · exact gen ∅ (empty_subset _) 0 (by simp) d0 h
  · refine gen _ Subset.rfl (fun _ => 1 / 3) (by norm_num) (fun i => ?_) (h.trans ?_)
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      rcases (S.coreArithmeticDef_324.filter fun β => β.1 = i).eq_empty_or_nonempty with e | ⟨β, e⟩
      · simpa [e] using d0 i
      have h1 : (S.coreArithmeticDef_324.filter fun β => β.1 = i).card ≤ S.val i := card_le_card (filter_subset_filter _ hn)
      have h2 := (mem_filter.1 e).2 ▸ (mem_filter.1 (mem_filter.1 e).1).2
      have h3 := hd i
      have : ((S.coreArithmeticDef_324.filter fun β => β.1 = i).card : ℝ) ≤ 3 * S.d i := by
        exact_mod_cast (by omega : ((S.coreArithmeticDef_324.filter fun β => β.1 = i).card : ℤ) ≤ 3 * S.d i)
      linarith
    · rw [sum_div]
      exact sum_le_sum fun β h => by linarith [(hl β h).1]
  · refine gen {S.log_eventually_lem_8 β, β} (by simp [insert_subset_iff, a, hfe β a]) (fun _ => 1) (by simp) (fun i => ?_) ?_ <;>
      rw [sum_pair (ne β a)]
    · split_ifs with h1 h2 h2
      · rw [← h2]
        exact_mod_cast b.resolve_left fun k => k (h1.trans h2.symm)
      · simpa [h1] using hp _ (hfe β a)
      · simpa [h2] using hp β a
      · simpa using d0 i
    · linarith [(hl β a).2]
  · have n1 : γ ≠ S.log_eventually_lem_8 β := fun e => b (e ▸ c)
    have polynomial_rings_not_lem_24 : S.log_eventually_lem_8 γ ≠ S.log_eventually_lem_8 β := fun e => b (e ▸ c')
    refine gen {S.log_eventually_lem_8 β, S.log_eventually_lem_8 γ, γ} (by simp [insert_subset_iff, a', hfe β a, hfe γ a'])
      (fun δ => if δ = S.log_eventually_lem_8 β then 1 else 1 / 2) (fun δ => by split_ifs <;> norm_num) (fun i => ?_) ?_ <;>
      rw [sum_insert (by simp [n1.symm, polynomial_rings_not_lem_24.symm]), sum_pair (ne γ a'), if_pos rfl, if_neg n1, if_neg polynomial_rings_not_lem_24]
    · rw [c, c']
      split_ifs with h1 h2 h2
      · exact (b (h1.trans h2.symm)).elim
      · simpa [h1] using hp _ (hfe β a)
      · linarith [h2 ▸ hp β a]
      · simpa using d0 i
    · linarith [(hl β a).2, (hl γ a').2]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
