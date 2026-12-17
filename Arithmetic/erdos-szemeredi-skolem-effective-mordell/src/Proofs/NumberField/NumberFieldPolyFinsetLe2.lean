module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

private theorem aux_le_lem_8756 {a b : ℕ} (h : a ≤ b) : auxDef_661 a ≤ auxDef_661 b := by
  unfold auxDef_661
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_10724 : auxDef_3600 := by
  intro A C hS hN N M
  induction N with
  | zero => intro c u0 _ _; exact ⟨Nat.factorial_pos _, fun k k' _ _ _ => by simp [recSeq_2]⟩
  | succ N ih =>
    intro c u0 hc hu
    refine ⟨Nat.factorial_pos _, ?_⟩
    by_cases h : c (Fin.last N) = 0
    · have aux_sym_6589 := (ih (fun i => c i.castSucc) (fun i => u0 i.succ) (fun i => hc _) (fun i => hu _)).2
      have hB : finsetSumDef_49 A C N M + 1 ≤ finsetSumDef_49 A C (N + 1) M := by
        unfold finsetSumDef_49
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      have hd : skolemPeriod_2 N ∣ skolemPeriod_2 (N + 1) :=
        Nat.factorial_dvd_factorial (aux_le_lem_8756 (Nat.factorial_le (Nat.le_succ N)))
      intro k k' hk hk' hm
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      rw [hS N c u0 h, hS N c u0 h]
      exact aux_sym_6589 k k' (by omega) (by omega)
        (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.of_dvd hd hm))
    · have hB : skolemPeriod_2 (N + 1) * (auxDef_11828 A C (N + 1) M + 1) ≤ finsetSumDef_49 A C (N + 1) M := by
        unfold finsetSumDef_49
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      intro k k' hk hk' hm
      exact hN N M c u0 h hc hu k k' (by omega) (by omega) hm

end aux_sym_5167.AuxNs191.AuxNs380
