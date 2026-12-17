module
public import Proofs.General.AuxLemmas1262

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma aux_eq_lem_7338 : auxDef_5059 = auxDef_2559 160 := rfl

private lemma aux_eq_lem_16153 : auxDef_12270 = auxDef_2559 2170 := rfl

private lemma aux_le_lem_8198 {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ auxDef_2559 k := by
  unfold auxDef_2559
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma log_le_lem_223 {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have aux_sym_5417 : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have h_step_11541 : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma log_le_of_weierstrass_number_field_lem_4 (hN : AuxNs4284.auxDef_3197) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h_step_17156 : 2 ^ 16 ≤ p) (h_step_34892 : ¬ weierstrassMatrixZmodDef_4 W p) :
    finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) h_step_17156
  have h := hN F W p hΔ hp h3 h_step_34892
  have h80 := log_le_lem_223 h_step_17156
  simp only [AuxNs4284.auxDef_6670, Nat.cast_ofNat] at h
  linarith

theorem aux_lem_4705 : auxDef_5416 := by
  intro hN F _ _ W p hΔ hp h_step_7003 _ h_step_34892
  have h_step_17156 : 2 ^ 16 ≤ p := by
    rw [aux_eq_lem_7338] at h_step_7003
    exact le_trans (aux_le_lem_8198 (by norm_num)) h_step_7003
  exact log_le_of_weierstrass_number_field_lem_4 hN W hΔ hp h_step_17156 h_step_34892

theorem aux_lem_4915 : auxDef_8424 := by
  intro hN F _ _ W p hΔ hp h_step_7003 _ h_step_34892
  have h_step_17156 : 2 ^ 16 ≤ p := by
    rw [aux_eq_lem_16153] at h_step_7003
    exact le_trans (aux_le_lem_8198 (by norm_num)) h_step_7003
  exact log_le_of_weierstrass_number_field_lem_4 hN W hΔ hp h_step_17156 h_step_34892

end AuxNs3019
