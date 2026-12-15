module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs124

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsCardExistsPred50 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {S' : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + 2 * AnalyticZeroFree.artinGaloisDef_72 (Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))

theorem convex_measure_eq_lem_2888 : IsCardExistsPred50 := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc S' h_le_hyp_13532 hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  set T := sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_29554 : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_eq_hyp_1070 : T ≤ h := by simpa using hR.env.polynomial_rings_le_lem_1844
  have ha : 2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (convexMeasureDef_276 β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by
        unfold convexMeasureDef_756
        nlinarith [mul_nonneg (le_trans val_fld_2864.le h_eq_hyp_1070) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) val_fld_2864 hle
  have h_le_hyp_8702 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg prop_fld_1538 (Real.rpow_nonneg val_fld_2864.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_hyp_29554 (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
  have complex_analytic_lt_lem_12 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul val_fld_2864.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul h_step_hyp_29554 (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (Real.rpow_nonneg val_fld_2864.le _)
            (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
  have h_mem_hyp_1942 : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hk : AnalyticZeroFree.artinGaloisDef_72 (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold AnalyticZeroFree.artinGaloisDef_72
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := le_trans (Real.rpow_nonneg val_fld_2864.le _) he
  have h_step_hyp_40234 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have h_step_hyp_50432 : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + 2 * AnalyticZeroFree.artinGaloisDef_72 (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * ConvexMeasureNs1482.tendstoDef sc 8 := by rw [h_step_hyp_50432]; nlinarith
    _ = 6 * ConvexMeasureNs1482.tendstoDef sc 8 * 1 := by ring
    _ ≤ 6 * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left h_step_hyp_40234 (by positivity)

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs124
