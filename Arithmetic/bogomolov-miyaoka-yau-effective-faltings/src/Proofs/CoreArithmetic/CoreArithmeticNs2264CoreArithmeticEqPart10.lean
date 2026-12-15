import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_21342 : IsMatrixLinearEqPred1298 := by
  intro hS L _ S val_fld_652 conn
  obtain ⟨hd, -, -, h_norm_le_hyp_172, h_step_hyp_22738, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.coreArithmeticDef_324, β ∈ S.convexMeasureDef_14 := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.coreArithmeticDef_324, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((h_step_hyp_22738 val_fld_652 β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.coreArithmeticDef_324, β.1 ∉ s ∧ (S.log_eventually_lem_8 β).1 ∈ s := by
    rintro s ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.coreArithmeticDef_324, β.1 ∉ s ∧ (S.matrix_linear_eq_lem_3368 β).1 = k} ⟨j, .inl ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.convexMeasureDef_14
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((h_norm_le_hyp_172 β (hn β a) ((h_step_hyp_22738 val_fld_652 β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.prop_fld_1118]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.core_arithmetic_iff_lem_156.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a core_arithmetic_le_lem_4728
    · exact (hp β a).ne' ((val_fld_652.2 β (hn β a)).2 core_arithmetic_le_lem_2850)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.coreArithmeticDef_324, β.1 ≠ i ∧ (S.log_eventually_lem_8 β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (val_fld_652.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (val_fld_652.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (val_fld_652.1 i).2 e.symm, MatrixLinearNs2202.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.coreArithmeticDef_324 := by_contra fun k => k ⟨_, (h_step_hyp_22738 val_fld_652 γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.coreArithmeticDef_324.image (·.1))) fun i _ hi => (val_fld_652.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((val_fld_652.1 S.pos.some).1.trans (h1 _).le)

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
