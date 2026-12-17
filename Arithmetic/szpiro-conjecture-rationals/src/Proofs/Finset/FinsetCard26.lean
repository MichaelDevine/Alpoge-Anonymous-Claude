module
public import Proofs.Measure.MeasureEnnrealFinset

@[expose] public section

namespace AuxNs3019.AuxNs2509

private lemma of_finset_card_lem_20 {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, aux_sym_1270, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t aux_sym_1270
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem aux_lem_19590 : auxDef_2473 := by
  intro C h_step_3579 h_step_28906 aux_sym_7634 h_step_5210 σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | aux_sym_1463 q.1 q.2 ∧ 0 < σ * aux_sym_2112 q.1 q.2 ∧
    ((σ * aux_sym_2112 q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ auxDef_12425 σ X (X ^ 2) ∧ aux_sym_1463 q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (aux_sym_7634 σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    h_step_5210 σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := of_finset_card_lem_20 _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, auxDef_12425, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h_step_23599, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, h_step_23599⟩
      · exact Or.inr ⟨⟨h_step_23599, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, h_step_23599⟩ | ⟨hP, -⟩)
      · exact ⟨h_step_23599, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have h_step_19093 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : measureDef_10 σ ≤ 1 := (h_step_28906 σ hσ).2.2.1
  have aux_sym_5406 : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have h_step_13362 : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := h_step_3579 σ hσ X hX
  rw [hcard, auxDef_10586]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - measureDef_10 σ / sumDef_165 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - measureDef_10 σ / sumDef_165 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * measureDef_10 σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg h_step_19093
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end AuxNs3019.AuxNs2509
