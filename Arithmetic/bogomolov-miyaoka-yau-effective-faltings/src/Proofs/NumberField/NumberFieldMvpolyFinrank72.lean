import Proofs.NumberField.NumberFieldPlaceMvpolyMem5

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

theorem aux_lem_18914 : auxDef_1530 := by
  intro hFE h_step_109 h_step_36498 F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, h_step_36501, h_step_19360, h_step_5685, h_step_31637⟩ := hFE F n hn
  have h_step_48275 : 40 ≤ c.θ := h_step_31637.trans c.size.1
  have h_step_37396 : 4 * (aux_sym_2211 Δ + Real.log (3 * finrankExpDef F)) ≤ c.θ := h_step_5685.trans c.size.1
  obtain ⟨y, hy, h_step_12338, h_step_47938, h_step_23845, h_step_50349, h_step_21982⟩ := h_step_109 F ι κ Φ Ψ n k c Δ hΦ h_step_36501 h_step_37396 h_step_48275
  have aux_sym_2075 : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, h_step_23455, aux_sym_7333, h_step_34806, h_step_43959, hM, h_step_47873, h_step_52389, h_step_30655, h_step_23509⟩ :=
    h_step_36498 F ι κ Φ Ψ n k c Δ _ h_step_36501 h_step_23845 h_step_37396 aux_sym_2075
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact h_step_23845 (by simp)
    · exact h0
  have aux_sym_9068 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_3898 := c.aux_sym_10411
  refine ⟨⟨Δ, y, U, M, ⟨h_step_36501, h_step_23455, aux_sym_7333, h_step_23845⟩, ⟨h_step_19360, h_step_34806, h_step_43959, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨h_step_5685, h_step_48275, hM, ?_, h_step_50349⟩, h_step_12338, h_step_47938, ⟨h_step_47873, ?_⟩, h_step_23509⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) aux_sym_9068
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * aux_sym_4393 U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end aux_sym_5167.Flat
