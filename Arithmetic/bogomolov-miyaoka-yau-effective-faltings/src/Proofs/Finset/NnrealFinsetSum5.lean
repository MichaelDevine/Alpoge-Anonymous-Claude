import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_27562 : auxDef_9351 := by
  intro hS L _ S aux_sym_1380 conn
  obtain ⟨hd, -, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  have hn : ∀ β ∈ S.aux_sym_1207, β ∈ S.aux_decl_114 := fun β h => (mem_filter.1 h).1
  have hp : ∀ β ∈ S.aux_sym_1207, 0 < S.d β.1 := fun β h => (mem_filter.1 h).2
  have hfe := fun β h => ((h_step_20114 aux_sym_1380 β (hn β h)).2 h).2
  have one : ∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) →
      ∃ β ∈ S.aux_sym_1207, β.1 ∉ s ∧ (S.aux_sym_3399 β).1 ∈ s := by
    rintro s ⟨i, aux_sym_7635, aux_sym_4725⟩ ⟨j, aux_sym_7167, aux_sym_4350⟩
    by_contra h
    push Not at h
    have := conn {k | k ∉ s ∧ 0 < S.d k ∨ ∃ β ∈ S.aux_sym_1207, β.1 ∉ s ∧ (S.aux_sym_2786 β).1 = k} ⟨j, .inl ⟨aux_sym_7167, aux_sym_4350⟩⟩ fun γ hγ => by
      by_cases n : γ ∈ S.aux_decl_114
      · rcases hγ with ⟨a, b⟩ | ⟨β, a, b, c⟩
        · exact .inr ⟨γ, mem_filter.2 ⟨n, b⟩, a, rfl⟩
        · rcases ((h_step_54295 β (hn β a) ((h_step_20114 aux_sym_1380 β (hn β a)).2 a).1).2.2.2 γ n).1 c.symm with rfl | rfl <;>
            rw [S.aux_sym_5386]
          · exact .inl ⟨b, hp β a⟩
          · exact .inl ⟨h β a b, hp _ (hfe β a)⟩
      · rwa [S.aux_iff_lem_272.1 n]
    rcases this.ge (Set.mem_univ i) with ⟨a, -⟩ | ⟨β, a, -, rfl⟩
    · exact a aux_sym_7635
    · exact (hp β a).ne' ((aux_sym_1380.2 β (hn β a)).2 aux_sym_4725)
  have alt : ∀ i, 0 < S.d i → S.d i = ∑ j, S.d j ∨ ∃ β ∈ S.aux_sym_1207, β.1 ≠ i ∧ (S.aux_sym_3399 β).1 = i := fun i hi =>
    or_iff_not_imp_left.2 fun h => one {i} ⟨i, rfl, hi⟩ (by_contra fun h' => h (sum_eq_single i
      (fun j _ hj => (aux_sym_1380.1 j).1.eq_or_lt.elim .symm fun k => (h' ⟨j, hj, k⟩).elim) (by simp)).symm)
  refine ⟨one, fun h i => (aux_sym_1380.1 i).1.lt_of_ne fun e => ?_, fun h => ?_, fun c h1 h2 => ?_⟩
  · have := hd i
    rw [← e, (aux_sym_1380.1 i).2 e.symm, AuxNs5357.val, h] at this
    simp at this
  · obtain ⟨γ, hγ⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨β, hβ⟩ : ∃ β, β ∈ S.aux_sym_1207 := by_contra fun k => k ⟨_, (h_step_20114 aux_sym_1380 γ hγ).1.2 fun e => k ⟨_, e⟩⟩
    exact (alt _ (hp β hβ)).elim (fun e => ⟨β, hβ, .inr e⟩) fun ⟨δ, a, b, c⟩ => ⟨δ, a, .inl (c ▸ b.symm)⟩
  · rw [← sum_subset (subset_univ (S.aux_sym_1207.image (·.1))) fun i _ hi => (aux_sym_1380.1 i).1.eq_or_lt.elim .symm fun k =>
      (alt i k).elim (fun e => ((h1 i).not_ge (e ▸ h2)).elim) fun ⟨β, a, _, c⟩ =>
        (hi (mem_image.2 ⟨_, hfe β a, c⟩)).elim]
    refine (sum_le_card_nsmul _ _ c fun i _ => (h1 i).le).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_image_le) ((aux_sym_1380.1 S.pos.some).1.trans (h1 _).le)

end aux_sym_5167.AuxNs6291.AuxNs3879
