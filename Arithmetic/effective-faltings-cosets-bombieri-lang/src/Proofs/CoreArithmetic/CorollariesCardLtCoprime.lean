module
public import Proofs.CoreArithmetic.CorollariesProd106

@[expose] public section

namespace Corollaries

private theorem card_lt_of_coprime_lem {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_step_hyp_9328 : q.Coprime d) :
    ∃ c : ℕ, ((Finset.range k).filter (fun i => q ∣ n + i * d)).card =
      k / q + if c % q < k % q then 1 else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨((-(n : ZMod q)) * ↑(ZMod.unitOfCoprime d h_step_hyp_9328.symm)⁻¹).val, ?_⟩
  rw [← Nat.count_modEq_card k hq, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.eq_mul_inv_iff_mul_eq,
    ZMod.coe_unitOfCoprime, eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [add_comm]

theorem card_le_of_coprime_lem_12 {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_step_hyp_9328 : q.Coprime d) :
    ((Finset.range k).filter (fun i => q ∣ n + i * d)).card ≤ k / q + 1 := by
  obtain ⟨c, hc⟩ := card_lt_of_coprime_lem n k hq h_step_hyp_9328
  rw [hc]
  split_ifs <;> omega

theorem card_le_of_coprime_lem_4 {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_step_hyp_9328 : q.Coprime d) :
    k / q ≤ ((Finset.range k).filter (fun i => q ∣ n + i * d)).card := by
  obtain ⟨c, hc⟩ := card_lt_of_coprime_lem n k hq h_step_hyp_9328
  rw [hc]
  exact Nat.le_add_right _ _

end Corollaries
