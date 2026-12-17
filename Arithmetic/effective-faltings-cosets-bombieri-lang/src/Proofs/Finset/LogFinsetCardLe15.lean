module
public import Proofs.General.Log13

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs5956

theorem log_card_le_of_finset_lem_13 (X : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ X)
    (aux_sym_3898 : ∀ x ∈ s, ∀ y ∈ s, x < y → 2 * x ≤ y) : s.card ≤ Nat.log 2 X + 1 := by
  induction X using Nat.strong_induction_on generalizing s with
  | _ X ih =>
  rcases s.eq_empty_or_nonempty with rfl | aux_sym_8036
  · simp
  have hm : s.max' aux_sym_8036 ∈ s := s.max'_mem aux_sym_8036
  have hsub : ∀ x ∈ s.erase (s.max' aux_sym_8036), 1 ≤ x ∧ x ≤ X / 2 := by
    intro x hx
    obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
    have hlt : x < s.max' aux_sym_8036 := lt_of_le_of_ne (s.le_max' x hxs) hxm
    have h2 := aux_sym_3898 x hxs _ hm hlt
    have h_step_16289 := (hs _ hm).2
    exact ⟨(hs x hxs).1, by omega⟩
  have hcard : s.card = (s.erase (s.max' aux_sym_8036)).card + 1 := (Finset.card_erase_add_one hm).symm
  rcases Nat.lt_or_ge X 2 with hX | hX
  · have aux_sym_6647 : (s.erase (s.max' aux_sym_8036)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hsub x hx
      omega
    omega
  · have ih' := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s.erase (s.max' aux_sym_8036)) hsub
      (fun x hx y hy hxy =>
        aux_sym_3898 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have aux_sym_5417 : Nat.log 2 (X / 2) = Nat.log 2 X - 1 := Nat.log_div_base 2 X
    have hpos : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hX)
    omega

end AuxNs5956

theorem aux_lem_3269 : AuxNs5956 := by
  classical
  intro aux_sym_3898 b d X hb hd
  have h_step_10179 : {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1} =
      ↑((Finset.Icc 1 X).filter (fun a => ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1)) := by
    ext a
    simp [and_assoc]
  rw [h_step_10179, Set.ncard_coe_finset]
  apply AuxNs5956.log_card_le_of_finset_lem_13
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    obtain ⟨⟨hx1, -⟩, c, hc⟩ := hx
    obtain ⟨-, c', hc'⟩ := hy
    exact aux_sym_3898 x b c d y c' hx1 hb hd hc hc' hxy

end aux_sym_5167.AuxNs3164
