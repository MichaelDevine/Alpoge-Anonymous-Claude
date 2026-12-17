module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

namespace aux_sym_5167.AuxNs191

theorem aux_lem_12443 : auxDef_14188 := by
  intro d K e t₀ k κ β η s L M aux_sym_6587 G aux_sym_5082 hs h_step_9233 h_step_18742 h_step_50033 hL h_step_41843 hM ht₀ h_step_36732 hlu hG hκ
  have h_step_1181 : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast aux_sym_5082
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have aux_sym_4786 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have h_step_2774 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_step_27655 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_50033 hK0, mul_nonneg he0 hs0]
  have aux_sym_3898 : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg aux_sym_4786 (mul_nonneg hs0 aux_sym_6653), sub_nonneg.2 hM, mul_nonneg aux_sym_4786 (sub_nonneg.2 h_step_18742)]
  have h_step_4939 : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * h_step_2774
  have h_step_55305 : (K : ℝ) * ((1 - η) * L) ≤ K * aux_sym_6587 := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG aux_sym_4786
  have key : (K : ℝ) * aux_sym_6587 + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * aux_sym_6587 - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL aux_sym_3898]

end aux_sym_5167.AuxNs191
