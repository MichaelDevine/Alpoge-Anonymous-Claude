module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844NcardAbsExists

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CombinatoricsGraphNs922

theorem card_le_lem_666 (X : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ X)
    (val_fld_2332 : ∀ x ∈ s, ∀ y ∈ s, x < y → 2 * x ≤ y) : s.card ≤ Nat.log 2 X + 1 := by
  induction X using Nat.strong_induction_on generalizing s with
  | _ X ih =>
  rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · simp
  have hm : s.max' coeff_ne_zero_of_val_lem ∈ s := s.max'_mem coeff_ne_zero_of_val_lem
  have hsub : ∀ x ∈ s.erase (s.max' coeff_ne_zero_of_val_lem), 1 ≤ x ∧ x ≤ X / 2 := by
    intro x hx
    obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
    have hlt : x < s.max' coeff_ne_zero_of_val_lem := lt_of_le_of_ne (s.le_max' x hxs) hxm
    have h2 := val_fld_2332 x hxs _ hm hlt
    have h_eq_hyp_2828 := (hs _ hm).2
    exact ⟨(hs x hxs).1, by omega⟩
  have hcard : s.card = (s.erase (s.max' coeff_ne_zero_of_val_lem)).card + 1 := (Finset.card_erase_add_one hm).symm
  rcases Nat.lt_or_ge X 2 with hX | hX
  · have witt_subspace_eq_zero_lem_174 : (s.erase (s.max' coeff_ne_zero_of_val_lem)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hsub x hx
      omega
    omega
  · have ih' := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s.erase (s.max' coeff_ne_zero_of_val_lem)) hsub
      (fun x hx y hy hxy =>
        val_fld_2332 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have diff_on_diff_exists_lem_8 : Nat.log 2 (X / 2) = Nat.log 2 X - 1 := Nat.log_div_base 2 X
    have hpos : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hX)
    omega

end CombinatoricsGraphNs922

theorem abs_exists_lem_50 : CombinatoricsGraphNs922 := by
  classical
  intro val_fld_2332 b d X hb hd
  have h_closed_hyp_32 : {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1} =
      ↑((Finset.Icc 1 X).filter (fun a => ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1)) := by
    ext a
    simp [and_assoc]
  rw [h_closed_hyp_32, Set.ncard_coe_finset]
  apply CombinatoricsGraphNs922.card_le_lem_666
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    obtain ⟨⟨hx1, -⟩, c, hc⟩ := hx
    obtain ⟨-, c', hc'⟩ := hy
    exact val_fld_2332 x b c d y c' hx1 hb hd hc hc' hxy

end Arithmetic2.CoreArithmeticNs1844
