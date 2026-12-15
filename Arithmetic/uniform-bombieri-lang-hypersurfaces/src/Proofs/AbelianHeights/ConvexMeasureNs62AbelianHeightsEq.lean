module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart6
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsPrimePart2
public import Proofs.ArtinGalois.ConvexMeasureNs62HelpersIdealIffPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart3
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module
open scoped Classical

theorem abelian_heights_eq_lem_950 : IsMatrixZmodEqPred2 := by
  intro h_finrank_le_hyp_46 L _ _ ι p _ τ j ξ ψ Z g hp hτ _ hψ hmo IsConvexMeasureExistsPred82
  obtain ⟨N, A, r, b, β, n, m, R, hR, h_step_hyp_52242⟩ := h_finrank_le_hyp_46 p ψ.det (le_trans (by norm_num) hp) hψ
  obtain ⟨e, H, M, _, _, _, _, _, κ, ζ, W, P, γ₀, M', _, _, _, κ', ρ, hζ, h_card_le_hyp_96, hΔ, h_le_hyp_6852, h_step_hyp_15398, hκ',
    h_step_hyp_998, hρ, h_lt_hyp_894, hH, h_step_hyp_3308, hle, h_step_hyp_44916⟩ := artin_galois_prop_of_matrix_prime_lem_6 ι hp τ j ξ hτ hR h_step_hyp_52242 ψ rfl hmo
  let _ : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
  have : IsScalarTower L M M' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨h_eq_hyp_1620, hsize⟩ := abelian_heights_prop_of_galois_prime_lem_2 ι hp τ j ξ hτ hζ h_card_le_hyp_96 hΔ P h_le_hyp_6852 γ₀ h_step_hyp_15398 κ' hκ' h_step_hyp_998 hR
    ψ rfl e hle H hH h_step_hyp_3308 h_step_hyp_44916 ρ hρ h_lt_hyp_894 Z g IsConvexMeasureExistsPred82
  set c : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 8 with hc
  set S : HeightOneSpectrum (𝓞 M') → ℝ := fun w' => ∑ w ∈ Z,
    if IsPrimeSpectrumIdealPrimeSpectrumEqPred w' w then g w * primeSpectrumIdealPrimeSpectrumDef (F := L) w' else 0 with hS
  have hS0 : ∀ w', 0 ≤ c * S w' := fun w' => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w hw => by
      split_ifs
      · exact mul_nonneg (IsConvexMeasureExistsPred82 w hw).2.2.1.le (Nat.cast_nonneg _)
      · exact le_rfl)
  have h_step_hyp_56518 := abelian_heights_lt_lem_70 M' ρ (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) p (2 * N)
    A (fun w' => c * S w') Fact.out (by have := hR.pos.1; omega)
    (le_trans hR.pole (Nat.mul_le_mul_left _ (by omega))) h_lt_hyp_894 hS0 h_eq_hyp_1620 hsize
  rw [witt_subspace_eq_lem_1570, witt_subspace_eq_lem_1570] at h_step_hyp_56518
  have hsum : (∑ᶠ w', c * S w' * log (Ideal.absNorm w'.asIdeal)) =
      c * ∑ᶠ w', S w' * log (Ideal.absNorm w'.asIdeal) := by
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_assoc _ _ _
  have key : c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L) ≤
      2 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3) := by
    rw [← prime_spectrum_sum_mem_lem (M := M') Z g, ← mul_div_assoc, ← hsum]
    exact h_step_hyp_56518
  have hlhs : (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L =
      2 * (c * ((∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L)) := by
    rw [hc]
    ring
  rw [hlhs]
  linarith

end Corollaries.ConvexMeasureNs62
