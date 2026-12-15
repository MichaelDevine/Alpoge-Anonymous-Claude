module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_2540 (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (h_le_hyp_3762 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (ArtinGaloisNs2082 m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (ArtinGaloisNs2082 m : ℝ) := by
    have h : 1 ≤ ArtinGaloisNs2082 m := by
      unfold ArtinGaloisNs2082
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have matrix_linear_eq_zero_lem_1390 : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have h_le_hyp_12296 : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (ArtinGaloisNs2082 m : ℝ) :=
    mul_le_mul h_le_hyp_12296 hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (ArtinGaloisNs2082 m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (ArtinGaloisNs2082 m : ℝ)) := by ring
  rw [h5]
  linarith

theorem convex_measure_le_lem_164 (a b : ℕ) : ∃ c : ℕ, ∀ (sc : CoreArithmeticNs3364) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ConvexMeasureNs1482.tendstoDef sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ h_le_hyp_10286
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos val_fld_2864 _
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg val_fld_2864.le]
  rw [h_sum_hyp_8, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end ArtinDedekindLSeries.Filter
