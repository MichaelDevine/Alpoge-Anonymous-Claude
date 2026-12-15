module
public import Proofs.AbelianHeights.CorollariesIdealNormIdealPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem abelian_heights_lt_lem_70 : PrimeSpectrumIdealNormIdealStruct22 := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg h_eq_hyp_1620 h_mem_hyp_368
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := ideal_norm_ideal_le_of_prime_spectrum_norm_lem (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg h_eq_hyp_1620 h_mem_hyp_368
  have h_eq_hyp_7622 : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have diff_on_diff_exists_lem_8 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := h_eq_hyp_7622 j₁
    have := h_eq_hyp_7622 j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have val_fld_5594 : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg val_fld_5594 hX]

end Corollaries
