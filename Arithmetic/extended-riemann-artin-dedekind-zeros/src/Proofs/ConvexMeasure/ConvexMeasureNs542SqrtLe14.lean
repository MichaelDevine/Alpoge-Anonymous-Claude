module
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs542

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398 ArtinDedekindLSeries.ConvexMeasureNs1488

theorem sqrt_le_lem_14 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc hN hR P hP
  have prop_fld_1586 : Θ ^ 2 ≤ sc.T := hR.env.prop_fld_1010
  have h_eq_hyp_1070 : sc.T ^ 2 ≤ h := hR.env.polynomial_rings_le_lem_1844
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.log_le_fld_74
  have h_le_hyp_2382 : (convexMeasureDef_68 β r : ℝ) ≤ Θ := hR.val_fld_5334
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ convexMeasureDef_68 β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
      have := hN.val_fld_5168
      positivity
    have : 1 ≤ convexMeasureDef_68 β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold convexMeasureDef_68; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := hr1.trans h_le_hyp_2382
  have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have diff_on_diff_exists_lem_8 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log h_lt_hyp_200 h_step_hyp_49020
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ convexMeasureDef_68 β r := by positivity
  have h_sum_hyp_8 : core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold core_arithmetic_le_lem_5138
    have hA : (0 : ℝ) ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (convexMeasureDef_68 β r : ℝ) ^ 2 := by positivity
    have hB : ((convexMeasureDef_68 β r : ℝ) + 1) * (convexMeasureDef_68 β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (convexMeasureDef_68 β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (convexMeasureDef_68 β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 h_le_hyp_2382 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((convexMeasureDef_68 β r : ℝ) + 1) * (convexMeasureDef_68 β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((convexMeasureDef_68 β r : ℝ) + 1) * (convexMeasureDef_68 β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (convexMeasureDef_68 β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have h_le_hyp_15132 : Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    unfold convexMeasureDef_276; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by unfold convexMeasureDef_756; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, convexMeasureDef_648, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by
    unfold convexMeasureDef_756; nlinarith
  rw [hcoe]
  have val_fld_2864 : 0 < sc.T := by linarith
  calc (3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ * Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) h_le_hyp_15132 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ val_fld_2864 (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
        unfold ConvexMeasureNs1482.tendstoDef
        apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
        norm_num

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs542
