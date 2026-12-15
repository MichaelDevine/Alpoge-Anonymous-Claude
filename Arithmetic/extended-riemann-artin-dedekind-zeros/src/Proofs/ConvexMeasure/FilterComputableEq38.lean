module

public import Proofs.ConvexMeasure.FilterLogExistsPred34
public import Proofs.ConvexMeasure.FilterAbsLeLog
public import Proofs.ConvexMeasure.CoreArithmeticNs3658ConvexMeasureEq
public import Proofs.ConvexMeasure.FilterLogAbsLePart4
public import Proofs.ConvexMeasure.FilterLogAbsLePart6
public import Proofs.ConvexMeasure.FilterConvexMeasure1762
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.FilterLogLe974
public import Proofs.ConvexMeasure.FilterLogLe248
public import Proofs.ConvexMeasure.FilterHelpersConvexMeasureEq
public import Proofs.CoreArithmetic.FilterLogLe700
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe84

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem computable_eq_lem_38 (hH : IsExpGaloisExistsPred) (hR : IsPrimeCardExistsPred2) : IsLogExistsPred34 := by
  obtain ⟨h_step_hyp_44292, h_coeff_eq_hyp_48⟩ := log_exp_inj_le_lem
  obtain ⟨C1, c1, h1⟩ := convex_measure_le_of_log_inj_lem
  obtain ⟨PolynomialRingsNs1868, combinatoricsGraphDef_634, h4⟩ := sum_zmod_eq_lem_30 hH hR
  obtain ⟨PolynomialRingsNs2338, combinatoricsGraphDef_290, h5⟩ := log_abs_le_of_inj_lem hH
  obtain ⟨ArtinGaloisNs1898, matrix_linear_prop_lem_1382, h7⟩ := log_abs_le_of_inj_lem_24 hH
  obtain ⟨ArtinGaloisNs2926, cn, hn⟩ := convex_measure_le_of_log_inj_lem_6
  obtain ⟨Cb, hb⟩ := log_le_lem_700
  obtain ⟨CoreArithmeticNs816, matrix_linear_prop_of_prime_lem_26, hq⟩ := log_exists_lem_66 hH (combinatoricsGraphDef_290 + matrix_linear_prop_lem_1382)
  refine ⟨h_step_hyp_44292 + C1 + PolynomialRingsNs1868 + PolynomialRingsNs2338 + ArtinGaloisNs1898 + ArtinGaloisNs2926 + Cb + CoreArithmeticNs816 + 1, c1 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + matrix_linear_prop_lem_1382 + cn + matrix_linear_prop_of_prime_lem_26, ?_⟩
  generalize h_step_hyp_33144 : h_step_hyp_44292 + C1 + PolynomialRingsNs1868 + PolynomialRingsNs2338 + ArtinGaloisNs1898 + ArtinGaloisNs2926 + Cb + CoreArithmeticNs816 + 1 = C
  generalize h_step_hyp_53444 : c1 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + matrix_linear_prop_lem_1382 + cn + matrix_linear_prop_of_prime_lem_26 = c
  intro w sc g h_card_lt_hyp h_eq_hyp_6070 hΛ h_step_hyp_17974 ε Θ r κ hε h_le_hyp_3762 hη hκ hrn h_le_hyp_2382 h_le_hyp_4042 h_le_hyp_13772 h_step_hyp_39054 h_le_hyp_4388 h_step_hyp_40896 h_eq_hyp_7168 ϖ i₀ kl val_fld_1420
    artin_galois_exists_lem_838 h_step_hyp_50300 hϖ h_ne_hyp_194 h_le_hyp_2592 N val_fld_4070 hN h_step_hyp_6686 m hm1 h_le_hyp_10594
  have hE : ConvexMeasureNs1330 c sc g := ⟨h_card_lt_hyp, h_eq_hyp_6070, hΛ, h_step_hyp_17974⟩
  have hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 :=
    ⟨hε, h_le_hyp_3762, hη, hκ, hrn, hm1, h_le_hyp_10594, h_le_hyp_2382, h_le_hyp_4042, h_le_hyp_13772, h_step_hyp_39054, h_le_hyp_4388, h_step_hyp_40896, h_eq_hyp_7168, artin_galois_exists_lem_838, h_step_hyp_50300, hϖ, h_ne_hyp_194, h_le_hyp_2592, hN,
      h_step_hyp_6686⟩
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_2576 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_hyp_10594) h_le_hyp_2382
  obtain ⟨E, h_nat_deg_ne_zero_hyp_8, hinj, h_mem_hyp_680, h_mem_hyp_2278, h_le_hyp_10650, h_step_hyp_37910, hreg⟩ :=
    h_coeff_eq_hyp_48 C (by omega) Θ κ m N h_le_hyp_2576 hm1 h_le_hyp_4388 h_step_hyp_40896 h_le_hyp_4042 h_le_hyp_6188 h_step_hyp_6686
  refine ⟨convexMeasureDef_156 E, h_nat_deg_ne_zero_hyp_8, hinj, h_mem_hyp_2278, fun R hR1 h_le_hyp_668 => ?_⟩
  have h_integrable_hyp_56 : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (convex_measure_le_lem_3250 ϖ h_le_hyp_10286 ha) hR1
  have matrix_linear_eq_lem_8308 : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have h_le_hyp_1842 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) E hreg
    h_mem_hyp_680 hinj _ h_mem_hyp_2278 h_step_hyp_37910 R (h_integrable_hyp_56 (by omega)) h_le_hyp_668
  rw [matrix_linear_eq_lem_8308] at h_le_hyp_1842
  refine ⟨h_le_hyp_1842.1, ?_⟩
  intro N₁ h_ne_zero_hyp_1750 hN₁ hN₁' h_step_hyp_58720 ζ hζ
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_9322, h_le_hyp_5894, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420
    (hS.mono (by omega) (by omega)) h_step_hyp_58720 _ h_le_hyp_10650 h_step_hyp_37910
  have h_le_hyp_6108 : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have h_step_hyp_58336 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ combinatoricsGraphDef_290 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (convex_measure_le_lem_4126 sc h_le_hyp_6108 (by omega)) h_step_hyp_9322
  have h_step_hyp_50608 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ matrix_linear_prop_lem_1382 ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (convex_measure_le_lem_4126 sc h_le_hyp_6108 (by omega)) h_step_hyp_9322
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => h_le_hyp_5894
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    (convexMeasureDef_156 E) hinj _ h_mem_hyp_2278 h_step_hyp_37910 R (h_integrable_hyp_56 (by omega)) h_le_hyp_668 N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420
    (hS.mono (by omega) (by omega)) (convexMeasureDef_156 E) hinj _ h_mem_hyp_2278 h_step_hyp_37910 (fun _ => Q) h_step_hyp_58336 hQl J
  have h_le_hyp_5908 := d2 N₁ hN₁ (le_trans (convex_measure_le_lem_526 sc hε (by omega) (by omega)) hN₁') h_step_hyp_58720 ζ hζ
  have val_fld_2352 := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    (convexMeasureDef_156 E) hinj _ h_mem_hyp_2278 h_step_hyp_37910 h_le_hyp_6108 (fun _ => Q) h_step_hyp_50608 hQl J h_step_hyp_58720 R (h_integrable_hyp_56 (by omega)) h_le_hyp_668
  obtain ⟨h_le_hyp_14736, h_eq_hyp_2426⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420
    (hS.mono (by omega) (by omega)) (convexMeasureDef_156 E) hinj _ h_mem_hyp_2278 h_step_hyp_37910 R (h_integrable_hyp_56 (by omega)) h_le_hyp_668
  have h_step_hyp_58892 := matrix_linear_le_lem_866 sc 5
  have h_deriv_hyp_4 := d1
  have h_eq_hyp_3136 := Le.core_arithmetic_le_lem_78 h_le_hyp_5908 h_step_hyp_58892
  have h_step_hyp_30910 := d3.trans h_step_hyp_58892
  have hsup := convex_measure_prop_lem_1762 (zmodDef_64 (𝓔 := convexMeasureDef_156 E) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) (convexMeasureDef_156 E) N ϖ R)
    (IsPolynomialRingsLtPred96 (N := N) (Q := fun _ => Q) (convexMeasureDef_156 E) fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
    (5 * m : ℝ≥0)
    (h_eq_hyp_66 := 5 * κ * (ArtinGaloisNs2082 m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * ConvexMeasureNs1482.tendstoDef sc 6) h_deriv_hyp_4 h_eq_hyp_3136 h_step_hyp_30910 (fun X hX => by
      have a := h_le_hyp_1842.2 X hX
      have b := val_fld_2352 X hX
      ring_nf at a b h_step_hyp_58892 ⊢
      linarith)
  have h_eq_hyp_4688 := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (ConvexMeasureNs1482.tendstoDef sc 6)
    (PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) (convexMeasureDef_156 E) N ϖ R)) hε h_le_hyp_3762 hκ hm1 h_le_hyp_10594 (by norm_num) (convex_measure_le_lem_1566 sc 6)
    (log_abs_le_lem_178 sc 6) h_le_hyp_14736 (by rw [mul_comm]; exact h_eq_hyp_2426)
  exact ⟨hsup.1, fun A X h_log_hyp_334 => (hsup.2 A X h_log_hyp_334).trans h_eq_hyp_4688⟩

theorem filter' (hH : IsExpGaloisExistsPred) : IsLogExistsPred34 :=
  computable_eq_lem_38 hH (artin_galois_eq_of_galois_lem_2 hH)

end ArtinDedekindLSeries.Filter
