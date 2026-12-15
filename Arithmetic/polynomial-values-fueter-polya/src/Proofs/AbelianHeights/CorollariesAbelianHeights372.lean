module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart18
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart5
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart11

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem abelian_heights_prop_lem_372 (c γ : ℕ) (hE : FinrankPrimeStruct2 c γ) (hC : AbelianHeightsStruct166)
    (hS : PrimeStruct60) : FinrankPrimeStruct6 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ abs_eq_lem_1044 hp hp'
  by_contra h_eq_hyp_6070
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, h_step_hyp_54196, hM2, h_eq_hyp_6426⟩ := core_arithmetic_le_lem_5200 hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_eq_hyp_7622 := abelian_heights_lt_lem_146 hC F κ a hκ₁ hκ ha habc (jInv W) p hp h_eq_hyp_6426
    (hS F W (Classical.arbitrary _) p _ hΔ (abs_eq_lem_1044 _) hp h_step_hyp_54196 hM hM2 h_eq_hyp_6070)
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := core_arithmetic_lt_lem_818 hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ abs_eq_lem_1044 hp h_eq_hyp_6070
  linarith

theorem abelian_heights_prop_lem_40 (c γ : ℕ) (hE : FinrankPrimeStruct2 c γ)
    (hCE : FinrankPrimeStruct30 c γ) (hR : AbelianHeightsStruct20) (hC : AbelianHeightsStruct166)
    (hS : PrimeStruct60)
    (h_le_hyp_1434 : PrimeStruct100) (h_step_hyp_54716 : FinrankPrimeStruct22) (h_step_hyp_42678 : AbelianHeightsStruct36) :
    FinrankPrimeStruct14 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨h_le_hyp_8662, h_step_hyp_54196, hM2, h_eq_hyp_6426⟩ := core_arithmetic_le_lem_5200 hd hκ₁ hκ ha hp'
  by_cases hnl : IsAbelianHeightsEqZeroPred6 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_eq_hyp_7622 := abelian_heights_lt_lem_60 hR F κ a hκ₁ hκ ha habc (jInv W₁) (jInv W₂) p hp h_eq_hyp_6426
      (h_le_hyp_1434 F W₁ W₂ p _ hΔ₁ h_ne_zero_hyp_408 hnl hp h_step_hyp_54196 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := core_arithmetic_lt_lem_818 hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact h_step_hyp_42678 F W₁ W₂ hΔ₁ h_ne_zero_hyp_408 (h_step_hyp_54716 F W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp h_le_hyp_8662 hcong hnl fun abs_eq_lem_1044 ↦
      abelian_heights_prop_lem_372 c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ abs_eq_lem_1044 hp hp')

end Corollaries
