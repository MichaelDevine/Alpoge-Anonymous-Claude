import Proofs.Derivation.DerivationMatrixDet29

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_2083 : auxDef_11927 := by
  intro hS hK hP h_step_54327 hB hL hW L _ S G e ζ lam D h_step_34892 h_step_21078
  obtain ⟨-, -, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.aux_sym_1207, S.aux_sym_3399 (S.aux_sym_3399 β) = β ∧ S.aux_sym_3399 β ∈ S.aux_sym_1207 := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_step_20114 D.aux_sym_1380 β hn).2 hβ
    ⟨(h_step_54295 β hn h.1).2.2.1, h.2⟩
  have h_step_17229 : ∀ β, 0 ≤ aux_sym_3447 S e lam β := fun β => by unfold aux_sym_3447; positivity
  have h_step_17827 := fun p => hW L S (aux_sym_3447 S e lam) p D.aux_sym_1380 fun β hβ =>
    ⟨h_step_17229 β, by unfold aux_sym_3447; rw [(hf β hβ).1, add_comm]⟩
  have h_step_37854 : 0 ≤ G.A e ζ := by
    unfold AuxNs120.A submoduleSumDef
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨h_step_17827 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, aux_sym_7269, aux_sym_1433⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.aux_sym_34 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (aux_sym_7269 i h.1 h.2)
  have sh := h_step_54327 L S G e ζ lam D
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := hL L S D.aux_sym_1380 D.conn
  by_cases aux_sym_3246 : ∃ i, ¬G.aux_sym_34 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.aux_sym_34 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.aux_sym_34 i} hsome aux_sym_3246
      have aux_sym_8036 : (S.aux_sym_3399 β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact h_step_17827 _ (.inr (.inr (.inl ⟨β, hβ, .inl aux_sym_8036, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact h_step_17827 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', aux_sym_8036, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := h_step_34892.trans (aux_sym_3490 5000 hd (le_trans (by norm_num) h_step_34892))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.aux_sym_1207.card := by exact_mod_cast hc
      have hsub : G.aux_sym_864 ⊆ S.aux_sym_1207 := filter_subset _ _
      have hcard : ((S.aux_sym_1207 \ G.aux_sym_864).card : ℝ) + G.aux_sym_864.card = S.aux_sym_1207.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have h_step_51652 : ∀ β ∈ S.aux_sym_1207 \ G.aux_sym_864, 1 / 10 ^ 11 ≤ aux_sym_3447 S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ h_step_51652).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => h_step_17229 β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.aux_sym_1207 \ G.aux_sym_864).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨h_step_17827 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, h_step_51652 β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.aux_sym_34 i := fun i hi => by_contra fun h => aux_sym_3246 ⟨i, h, hi⟩
    have hn : S.aux_decl_114 ≠ ∅ := fun h => h_step_21078.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (aux_sym_1247 h i))
    obtain ⟨β, hβ, h⟩ := aux_sym_2187 hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨h_step_17827 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end aux_sym_5167.AuxNs6291.AuxNs3879
