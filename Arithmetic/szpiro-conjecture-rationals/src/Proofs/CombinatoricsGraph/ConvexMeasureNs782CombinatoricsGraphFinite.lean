module
public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureNe

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private lemma combinatorics_graph_finite_of_card_lem {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t primeSpectrumIdealPrimeDef
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem combinatorics_graph_eq_lem_3638 : IsConvexMeasureEqPred42 := by
  intro C h_step_hyp_4060 h_step_hyp_32798 cardDef_78 h_step_hyp_5954 σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | IsPrimeDvdPred4 q.1 q.2 ∧ 0 < σ * wittSubspaceDef_222 q.1 q.2 ∧
    ((σ * wittSubspaceDef_222 q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ IsAbsLePred184 σ X (X ^ 2) ∧ IsPrimeDvdPred4 q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (cardDef_78 σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    h_step_hyp_5954 σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := combinatorics_graph_finite_of_card_lem _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, IsAbsLePred184, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h_step_hyp_26672, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, h_step_hyp_26672⟩
      · exact Or.inr ⟨⟨h_step_hyp_26672, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, h_step_hyp_26672⟩ | ⟨hP, -⟩)
      · exact ⟨h_step_hyp_26672, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have h_ncard_le_hyp_6 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : convexMeasureDef_480 σ ≤ 1 := (h_step_hyp_32798 σ hσ).2.2.1
  have deriv_coeff_nat_deg_le_lem_6 : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have h_le_hyp_3686 : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := h_step_hyp_4060 σ hσ X hX
  rw [hcard, convexMeasureDef_664]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - convexMeasureDef_480 σ / sumDef_466 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - convexMeasureDef_480 σ / sumDef_466 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * convexMeasureDef_480 σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg h_ncard_le_hyp_6
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end Corollaries.ConvexMeasureNs782
