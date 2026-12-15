import Proofs.WittSubspace.FlatExt

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

theorem polynomial_rings_eq_lem_4170 : IsWittSubspaceEqPred158 := by
  intro hFE h_step_hyp_146 h_ne_zero_hyp_1314 F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, h_le_hyp_10234, h_step_hyp_21900, h_step_hyp_6508, h_eq_hyp_5498⟩ := hFE F n hn
  have h_le_hyp_13396 : 40 ≤ c.θ := h_eq_hyp_5498.trans c.size.1
  have h_le_hyp_10488 : 4 * (logHeightFinrankDef_2 Δ + Real.log (3 * finrankExpDef_4 F)) ≤ c.θ := h_step_hyp_6508.trans c.size.1
  obtain ⟨y, hy, h_abs_hyp_36, h_eq_hyp_8354, h_le_hyp_6660, h_le_hyp_13918, h_step_hyp_24834⟩ := h_step_hyp_146 F ι κ Φ Ψ n k c Δ hΦ h_le_hyp_10234 h_le_hyp_10488 h_le_hyp_13396
  have log_height_le_lem_26 : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, h_le_hyp_6554, prop_fld_1538, h_dvd_hyp_148, h_sum_hyp_274, hM, h_step_hyp_54096, h_subset_hyp_240, h_le_hyp_8544, h_step_hyp_26574⟩ :=
    h_ne_zero_hyp_1314 F ι κ Φ Ψ n k c Δ _ h_le_hyp_10234 h_le_hyp_6660 h_le_hyp_10488 log_height_le_lem_26
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact h_le_hyp_6660 (by simp)
    · exact h0
  have prop_fld_1940 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have val_fld_2332 := c.abelian_heights_eq_lem_3072
  refine ⟨⟨Δ, y, U, M, ⟨h_le_hyp_10234, h_le_hyp_6554, prop_fld_1538, h_le_hyp_6660⟩, ⟨h_step_hyp_21900, h_dvd_hyp_148, h_sum_hyp_274, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨h_step_hyp_6508, h_le_hyp_13396, hM, ?_, h_le_hyp_13918⟩, h_abs_hyp_36, h_eq_hyp_8354, ⟨h_step_hyp_54096, ?_⟩, h_step_hyp_26574⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) prop_fld_1940
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * logNorm U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end Arithmetic2.Flat
