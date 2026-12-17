import Proofs.MvPolynomial.MvpolyPrimeLog8

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

theorem aux_le_lem_10302 {n d k K h e t₀ : ℕ} {κ aux_sym_9436 ly J lam s : ℝ} (hG : auxDef_1075 n d k K
    h e t₀ κ) (hlH : 0 < aux_sym_9436)
    (h_step_18595 : aux_sym_9436 ≤ ly) (aux_sym_5952 : J = 4 * ((d : ℝ) + 2) * aux_sym_9436) (aux_sym_6910 : lam = aux_sym_9436 / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, aux_sym_5082, -, -, -, -, -, -, aux_sym_10764, aux_sym_8976⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_step_1181 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have h_step_15765 : 0 < J := by rw [aux_sym_5952]; positivity
  have h_step_77 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [aux_sym_6910, aux_sym_5952]; field_simp
  have h_step_41741 : 0 ≤ lam := by rw [h_step_77]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg h_step_41741 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [aux_sym_6910]; exact div_le_div_of_nonneg_right h_step_18595 h_step_15765.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [h_step_77]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem aux_le_lem_5476 {n d k K h e t₀ : ℕ} {κ aux_sym_9436 lx ly J lam s : ℝ} (hG : auxDef_1075 n d k
    K h e t₀ κ) (hlH : 0 < aux_sym_9436)
    (h_step_13788 : aux_sym_9436 ≤ lx) (h_step_18595 : aux_sym_9436 ≤ ly) (aux_sym_5952 : J = 4 * ((d : ℝ) + 2) * aux_sym_9436) (aux_sym_6910 : lam = aux_sym_9436 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, aux_sym_5082, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_step_1181 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h_step_28154 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_step_15765 : 0 < J := by rw [aux_sym_5952]; positivity
  have h_step_77 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [aux_sym_6910, aux_sym_5952]; field_simp
  have h_step_41741 : 0 ≤ lam := by rw [h_step_77]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_step_6837 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) h_step_1181
  refine ⟨mul_nonneg h_step_41741 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [aux_sym_6910]; exact div_le_div_of_nonneg_right h_step_13788 h_step_15765.le
  have hy : lam ≤ ly / J := by rw [aux_sym_6910]; exact div_le_div_of_nonneg_right h_step_18595 h_step_15765.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have h_step_40754 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have aux_sym_8119 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_step_6837 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) h_step_28154
      _ = 1 * lam := by rw [h_step_77, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h_step_41741
  push_cast at hx3 h_step_40754 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end aux_sym_4781.AuxNs6450
