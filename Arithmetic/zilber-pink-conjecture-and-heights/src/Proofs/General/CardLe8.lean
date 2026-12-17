import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.S

theorem aux_le_lem_7154 (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem aux_lem_1730 : aux_sym_2662.S.AuxNs5739 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_step_28179 _ _ _ _ _ _ _ h_step_50145 h_step_39924 h_step_13959 aux_sym_4548 h_step_12023 h_step_6398
    C F _ _ _ _ _ D hD ι _ _ t P Q R h_step_21322 hQR h_step_5122
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ aux_sym_332 C (Set.range t) + aux_sym_332 C (Set.range (auxDef_2825 Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, aux_sym_9779, h_step_2609, hrk, ht, hx⟩ :=
      h_step_28179 C F D hD ι t P Q R h_step_21322 hQR h_step_5122
    have h_step_17358 : aux_sym_332 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      aux_le_lem_7154 _ _ _ _ h1 hrk
    have h_step_26873 := h_step_50145 C K ι t' l s r aux_sym_9779 h_step_2609
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      h_step_12023 C ι (aux_sym_48 C t' l s r) (h_step_39924 C K ι t' l s r aux_sym_9779 h_step_2609) (h_step_13959 C K ι t' l s r aux_sym_9779 h_step_2609 h_step_17358)
        (aux_sym_4548 C K ι t' l s r aux_sym_9779 h_step_2609 h_step_26873)
    obtain ⟨h_step_11361, h_step_11974⟩ := h_step_6398 C K ι t' l s r aux_sym_9779 h_step_2609 h_step_26873 i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans h_step_11974⟩
    rw [← ht i k]
    exact h_step_11361

end aux_sym_2662.S
