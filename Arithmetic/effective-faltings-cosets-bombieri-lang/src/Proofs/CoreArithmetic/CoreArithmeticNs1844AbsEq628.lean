module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open Finset

theorem abs_eq_lem_628 : IsCardProdExistsPred4 := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have coeff_ne_zero_of_val_lem : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' coeff_ne_zero_of_val_lem ∈ s := min'_mem s coeff_ne_zero_of_val_lem
    have hle : ∀ p ∈ s, s.min' coeff_ne_zero_of_val_lem ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' coeff_ne_zero_of_val_lem)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' coeff_ne_zero_of_val_lem)) \ t)
      (by rw [card_sdiff_of_subset primeSpectrumIdealPrimeDef, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' coeff_ne_zero_of_val_lem ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' coeff_ne_zero_of_val_lem) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' coeff_ne_zero_of_val_lem ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' coeff_ne_zero_of_val_lem ^ 3 = ∏ _p ∈ t, s.min' coeff_ne_zero_of_val_lem := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (primeSpectrumIdealPrimeDef hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff primeSpectrumIdealPrimeDef]
    calc s.min' coeff_ne_zero_of_val_lem ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' coeff_ne_zero_of_val_lem * (s.min' coeff_ne_zero_of_val_lem ^ 3 * ∏ p ∈ (s.erase (s.min' coeff_ne_zero_of_val_lem)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' coeff_ne_zero_of_val_lem * ((∏ p ∈ (s.erase (s.min' coeff_ne_zero_of_val_lem)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' coeff_ne_zero_of_val_lem)) \ t, p)]; gcongr

end Arithmetic2.CoreArithmeticNs1844
