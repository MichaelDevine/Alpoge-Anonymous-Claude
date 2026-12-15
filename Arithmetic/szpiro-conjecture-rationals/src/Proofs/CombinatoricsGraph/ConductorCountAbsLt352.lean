module

public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem abs_lt_lem_352 {V Z : ℝ} {m : ℕ} {a b : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, q ∈ S ↔ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m])
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((S.filter fun q => 0 < σ * wittSubspaceDef_222 q.1 q.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {q : ℤ × ℤ | q ∈ IsAbsLePred184 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]} := by
  ext q
  have habs : 0 < σ * wittSubspaceDef_222 q.1 q.2 → |wittSubspaceDef_222 q.1 q.2| = σ * wittSubspaceDef_222 q.1 q.2 := by
    rcases hσ with rfl | rfl <;> intro h
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.mp h)
  simp only [Finset.coe_filter, hS, IsAbsLePred184, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hV, IsConvexMeasureExistsPred82, ha, hb⟩, hpos⟩
    exact ⟨⟨hpos, habs hpos ▸ hV, IsConvexMeasureExistsPred82⟩, ha, hb⟩
  · rintro ⟨⟨hpos, hV, IsConvexMeasureExistsPred82⟩, ha, hb⟩
    refine ⟨⟨fun h => ?_, habs hpos ▸ hV, IsConvexMeasureExistsPred82, ha, hb⟩, hpos⟩
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos

theorem combinatorics_graph_eq_lem_3648 : CombinatoricsGraphNs346 := by
  intro h_step_hyp_63322 h_step_hyp_2292 V Z hV h_step_hyp_43244 IsConvexMeasureExistsPred82 m hm a b S hS
  have h1 := h_step_hyp_2292 1 (Or.inl rfl)
  have h2 := h_step_hyp_2292 (-1) (Or.inr rfl)
  have h_le_hyp_14548 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow IsConvexMeasureExistsPred82 (by norm_num)
  have sum_le_lem_332 : 0 ≤ V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by positivity
  rcases lt_or_ge V 1 with hV1 | hV1
  · have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨coeff_ne_zero_of_val_lem, hle, -⟩ := (hS q).mp hq
      have : (1 : ℝ) ≤ ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs coeff_ne_zero_of_val_lem
      linarith
    have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have h_step_hyp_35066 : V ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hV.le hV1.le (by norm_num)
    have h_le_hyp_7034 : 0 ≤ wittSubspaceDef_256 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 := by
      unfold wittSubspaceDef_256; have := h1.2.1; have := h2.2.1; positivity
    have h_eq_hyp_1326 : wittSubspaceDef_256 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold wittSubspaceDef_256
      nlinarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, Real.rpow_nonneg hV.le ((5 : ℝ) / 6)]
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h_le_hyp_7034]
    linarith
  · have hcard : (S.card : ℝ) =
        ({q : ℤ × ℤ | q ∈ IsAbsLePred184 1 V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) +
        ({q : ℤ × ℤ | q ∈ IsAbsLePred184 (-1) V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard :
          ℕ) := by
      rw [← abs_lt_lem_352 hS 1 (Or.inl rfl), ← abs_lt_lem_352 hS (-1) (Or.inr rfl),
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← Nat.cast_add]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, one_mul, neg_one_mul, neg_pos]
        constructor
        · intro hq
          rcases lt_trichotomy (wittSubspaceDef_222 q.1 q.2) 0 with h | h | h
          · exact Or.inr ⟨hq, h⟩
          · exact absurd h ((hS q).mp hq).1
          · exact Or.inl ⟨hq, h⟩
        · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
      · rw [Finset.disjoint_filter]
        intro q _ h
        simp only [neg_one_mul, neg_pos, not_lt]
        exact (one_mul (wittSubspaceDef_222 q.1 q.2) ▸ h).le
    have e1 := h_step_hyp_63322 1 (Or.inl rfl) V Z hV1 h_step_hyp_43244 m hm a b
    have e2 := h_step_hyp_63322 (-1) (Or.inr rfl) V Z hV1 h_step_hyp_43244 m hm a b
    rw [hcard, wittSubspaceDef_256, add_mul, add_div]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Corollaries.ConductorCount
