module
public import Proofs.Prime.PrimeProd
public import Proofs.Prime.PrimeFinsetCard

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open AuxNs4627

namespace AuxNs1554

theorem aux_le_lem_3217 (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ auxDef_6470 c k := by
  unfold auxDef_6470
  omega

theorem aux_le_lem_5164 (k : ℕ) : 10 ≤ auxDef_13462 k := by
  unfold auxDef_13462
  omega

theorem aux_le_lem_3649 (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (auxDef_2569 k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (auxDef_13462 k : ℝ) ^ k := by positivity
  unfold auxDef_2569
  push_cast
  rw [h]
  linarith

theorem aux_le_lem_6148 (k : ℕ) : 2 * (auxDef_13462 k : ℝ) ^ k ≤ (auxDef_2569 k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold auxDef_2569
  push_cast
  linarith

end AuxNs1554

open AuxNs1554 in
theorem aux_lem_21586 : AuxNs1554 := by
  intro c hB h_step_46734 h_step_21670 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (aux_le_lem_3217 c k).trans hx
  rw [card_le_lem_65]
  have h_step_12154 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have h_step_51443 : (0 : ℝ) ≤ x := by positivity
  by_cases h_step_36891 : auxDef_13462 k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          card_le_of_prime_prod_lem h_step_46734 h_step_21670 hInv k (auxDef_6470 c k) (auxDef_13462 k) (hB k hk) x t hx hx1
            h_step_36891 ((aux_le_lem_5164 k).trans h_step_36891)
      _ ≤ _ := by gcongr; exact aux_le_lem_3649 k
  · have hc : ((finsetDef_339 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast card_le_lem_359 x t hx1
    have aux_sym_3163 : (t : ℝ) ^ k ≤ (auxDef_13462 k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ auxDef_13462 k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (auxDef_13462 k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ h_step_12154]
          nlinarith
      _ ≤ _ := by gcongr; exact aux_le_lem_6148 k

end aux_sym_5167.AuxNs3164.AuxNs3439
