module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_6339 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma log_le_lem_414 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma log_le_lem_569 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem aux_lem_15122 : auxDef_3308 := by
  intro hR hT A hA F _ _ W p hΔ hp h_step_39048 h_step_34892
  have h_step_40194 := hA (finrank ℚ F) F rfl W hΔ
  have h_step_27543 := hR F W p hΔ hp (by omega) h_step_34892
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := log_le_lem_414 (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (aux_sym_4971 W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_step_39048
  have h_step_43002 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_step_54768 := mul_le_mul_of_nonneg_right h_step_43002 (aux_sym_6339 (aux_sym_4971 W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (logMinDisc_2 W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have h_step_7740 : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [auxDef_6670, auxDef_11648, Nat.cast_ofNat] at h_step_27543 ⊢
  push_cast
  linarith [log_le_lem_569]

end AuxNs3019.AuxNs4284
