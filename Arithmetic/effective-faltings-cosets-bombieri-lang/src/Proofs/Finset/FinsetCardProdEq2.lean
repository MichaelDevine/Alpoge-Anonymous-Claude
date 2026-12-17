module
public import Proofs.Computability.ComputableFinsetCard

public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open scoped Nat

namespace AuxNs1646

theorem aux_lem_29737 (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (h_step_18966 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have aux_sym_8036 : s.Nonempty := Finset.card_pos.1 (by omega)
  have aux_sym_2099 : ∀ a ∈ s, s.min' aux_sym_8036 ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' aux_sym_8036) (s : Set ℕ) := by
    intro a ha b hb hab
    have := aux_sym_2099 a ha
    have := aux_sym_2099 b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' aux_sym_8036), ?_, Finset.card_image_of_injOn hinj,
    s.min' aux_sym_8036, s.min'_mem aux_sym_8036, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := h_step_18966 _ (s.min'_mem aux_sym_8036) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (aux_sym_2099 a ha)

theorem le_of_finset_prod_lem_2 (s : Finset ℕ) (n : ℕ) (aux_sym_8200 : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have aux_sym_6647 : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [aux_sym_8200] at aux_sym_6647
  exact (Nat.factorial_pos n).ne' aux_sym_6647

end AuxNs1646

open AuxNs1646 in
theorem aux_lem_8456 : AuxNs1646 := by
  intro K hK m n hn s hs aux_sym_8200
  by_contra h_step_54295
  push Not at h_step_54295
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := aux_lem_29737 m s hs fun a ha b hb => h_step_54295 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (le_of_finset_prod_lem_2 s n aux_sym_8200 hx) (hD.trans aux_sym_8200)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => auxDef_8174 m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold finsetSumDef_84 at hn
  omega

end aux_sym_5167.AuxNs3164.AuxNs3439
