import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace aux_sym_5167.AuxNs1036

theorem aux_le_lem_5957 {H c k' len t₀ g : ℕ} {J : ℝ} (aux_sym_5952 : 0 < J) (hg : 1 ≤ g)
    (hH : H = g * (g + t₀ + 1)) (hk' : 1 ≤ k') (hw : ∀ a < len, H * (H + 2) ^ a ≤ k')
    (hc : c + 1 ≤ k') (γ' v : ℕ → ℝ)
    (hu : ∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ v (3 * a + 1) ∧ v (3 * a + 1) ≤ g * J)
    (hU : ∀ j < 3 * len, j % 3 ≠ 1 → J ≤ v j) :
    ∀ j < 3 * len, (if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) ≤ k' ∧
      0 ≤ (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) ∧
      (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) + 1 / k' ≤
        ((if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1 : ℕ) : ℝ) * (v j / J) := by
  intro j hj
  have h_step_53081 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have aux_sym_6640 : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_53081
  have aux_sym_6142 : 0 ≤ 1 / (k' : ℝ) := by positivity
  by_cases h1 : j % 3 = 1
  · simp only [h1, ite_true]
    have ha : j / 3 < len := by omega
    obtain ⟨hγ, hlo, hhi⟩ := hu (j / 3) ha
    have h_step_16832 : 3 * (j / 3) + 1 = j := by omega
    rw [h_step_16832] at hlo hhi
    refine ⟨hw _ ha, by positivity, ?_⟩
    have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have h_step_51876 : (H : ℝ) = g * (g + t₀ + 1) := by rw [hH]; push_cast; ring
    have h_step_8519 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hP : (1 : ℝ) ≤ ((H : ℝ) + 2) ^ (j / 3) := one_le_pow₀ (by linarith)
    set P : ℝ := ((H : ℝ) + 2) ^ (j / 3) with h_step_45036
    have h_step_4865 : γ' (j / 3) + 1 / g ≤ v j / J := by rw [le_div_iff₀ aux_sym_5952]; exact hlo
    have h_step_9361 : γ' (j / 3) + 1 / g ≤ g := le_of_mul_le_mul_right (hlo.trans hhi) aux_sym_5952
    have h_step_30961 : 0 ≤ 1 / (g : ℝ) := by positivity
    have h_step_44158 : (H : ℝ) * (1 / g) = g + t₀ + 1 := by
      rw [h_step_51876]; field_simp
    have h_step_43303 : 0 ≤ (H : ℝ) * P := by positivity
    have aux_sym_6716 : (H : ℝ) * P * (γ' (j / 3) + 1 / g) ≤ (H : ℝ) * P * (v j / J) :=
      mul_le_mul_of_nonneg_left h_step_4865 h_step_43303
    have aux_sym_7381 : (H : ℝ) * P * (γ' (j / 3) + 1 / g) = H * P * γ' (j / 3) + P * (g + t₀ + 1) := by
      rw [← h_step_44158]; ring
    have hd : 0 ≤ (g : ℝ) + t₀ + 1 - γ' (j / 3) := by linarith
    have step3 : 0 ≤ (P - 1) * ((g : ℝ) + t₀ + 1 - γ' (j / 3)) := mul_nonneg (by linarith) hd
    push_cast
    rw [← h_step_45036]
    nlinarith
  · simp only [h1, ite_false]
    refine ⟨hc, by positivity, ?_⟩
    have aux_sym_6589 : J ≤ v j := hU j hj h1
    have h_step_4865 : 1 ≤ v j / J := by rw [le_div_iff₀ aux_sym_5952]; linarith
    have hc0 : (0 : ℝ) ≤ c := by positivity
    push_cast
    nlinarith

end aux_sym_5167.AuxNs1036
