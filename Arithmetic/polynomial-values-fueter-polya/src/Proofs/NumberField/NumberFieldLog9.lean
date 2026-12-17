module
public import Proofs.NumberField.NumberFieldFinrankIdealLe13

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem aux_lem_15430 : numberFieldFinrankIdealDef_25 := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg h_step_9445 h_step_4221
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := finrank_ideal_le_of_number_field_lem (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg h_step_9445 h_step_4221
  have h_step_43670 : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have aux_sym_5417 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := h_step_43670 j₁
    have := h_step_43670 j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have aux_sym_9176 : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg aux_sym_9176 hX]

end AuxNs3019
