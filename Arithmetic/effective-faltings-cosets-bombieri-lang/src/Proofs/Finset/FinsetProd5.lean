module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open Finset

theorem aux_lem_13203 : finsetCardProdDef_2 := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have aux_sym_8036 : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' aux_sym_8036 ∈ s := min'_mem s aux_sym_8036
    have hle : ∀ p ∈ s, s.min' aux_sym_8036 ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, aux_sym_1270, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' aux_sym_8036)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' aux_sym_8036)) \ t)
      (by rw [card_sdiff_of_subset aux_sym_1270, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' aux_sym_8036 ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' aux_sym_8036) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' aux_sym_8036 ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' aux_sym_8036 ^ 3 = ∏ _p ∈ t, s.min' aux_sym_8036 := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (aux_sym_1270 hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff aux_sym_1270]
    calc s.min' aux_sym_8036 ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' aux_sym_8036 * (s.min' aux_sym_8036 ^ 3 * ∏ p ∈ (s.erase (s.min' aux_sym_8036)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' aux_sym_8036 * ((∏ p ∈ (s.erase (s.min' aux_sym_8036)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' aux_sym_8036)) \ t, p)]; gcongr

end aux_sym_5167.AuxNs3164
