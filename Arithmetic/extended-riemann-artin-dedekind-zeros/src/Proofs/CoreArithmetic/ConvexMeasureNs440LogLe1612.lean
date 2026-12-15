module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs958ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs958LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs958LogLe552
public import Proofs.CoreArithmetic.CoreArithmeticNs958CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.CoreArithmeticNs130

theorem log_le_lem_1612 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, AnalyticZeroFree.sumIntegralDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ),
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 ≤ 2 ^ e →
      Le (zmodZmodDef_238 𝓔 N (2 ^ e)) (convexMeasureDef_876 (coreArithmeticDef_2856 h) (κ * ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : MatrixLinearNs1586 κ m => 2 ^ e) v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs1586 κ m => q) 0 fun α => J₀ α.1))
        (MatrixLinearNs2814 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  obtain ⟨h_step_hyp_7820, hA⟩ := CoreArithmeticNs958.combinatorics_graph_le_lem_3190 hH
  obtain ⟨h_step_hyp_46326, hB⟩ := CoreArithmeticNs958.log_card_le_lem_106 hH
  obtain ⟨h_step_hyp_19470, hF⟩ := CoreArithmeticNs958.log_le_lem_552 hH
  refine ⟨max h_step_hyp_7820 (max h_step_hyp_46326 h_step_hyp_19470), fun ce hce LinearRecurrenceNs138 => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) LinearRecurrenceNs138
  obtain ⟨CoreArithmeticNs2008, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) LinearRecurrenceNs138
  obtain ⟨polynomialRingsDef_1176, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) LinearRecurrenceNs138
  refine ⟨max CA (max CoreArithmeticNs2008 polynomialRingsDef_1176), fun C hC => ?_⟩
  obtain ⟨coreArithmeticDef_2748, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨artinGaloisDef_92, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max coreArithmeticDef_2748 (max artinGaloisDef_92 cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS e q _ he matrix_linear_eq_zero_lem_1192 hq hq' a ha J₀ 𝓔 hE hN
  have h_step_hyp_61688 : coreArithmeticDef_2748 ≤ max 2 (max coreArithmeticDef_2748 (max artinGaloisDef_92 cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ max 2 (max coreArithmeticDef_2748 (max artinGaloisDef_92 cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max coreArithmeticDef_2748 (max artinGaloisDef_92 cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have norm_le_lem_26 : 2 ≤ max 2 (max coreArithmeticDef_2748 (max artinGaloisDef_92 cF)) := le_max_left _ _
  have coreArithmeticDef_2740 := fun v core_arithmetic_eq_lem_15176 => hA _ h_step_hyp_61688 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS e q he matrix_linear_eq_zero_lem_1192 hq hq' a ha J₀ 𝓔 hE hN v core_arithmetic_eq_lem_15176
  have h_step_hyp_1538 := fun v core_arithmetic_eq_lem_15176 => hB _ h_eq_hyp_5226 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS e q he matrix_linear_eq_zero_lem_1192 hq hq' a ha J₀ 𝓔 hE hN v core_arithmetic_eq_lem_15176
  have h_eq_hyp_3054 := fun v core_arithmetic_eq_lem_15176 => hF _ hcF B x w sc h η ε Θ m κ kl val_fld_1420 N R hS e q he matrix_linear_eq_zero_lem_1192 hq hq' a ha J₀ 𝓔 hE hN v core_arithmetic_eq_lem_15176
  have h_eq_hyp_5920 : ∀ i : Fin 3, injAbsDef_2 i = some (-1) ∨ injAbsDef_2 i = some (-2) ∨ injAbsDef_2 i = none := by
    intro i
    fin_cases i <;> simp [injAbsDef_2]
  have infPlaceFinPlaceDiscrDef : 0 < h := hS.hh
  have hϖ : 0 < coreArithmeticDef_2856 h := Real.toNNReal_pos.mpr (by positivity)
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one val_fld_5822
  have h_eq_hyp_1070 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ val_fld_5822 norm_le_lem_26) hS.prime_val_lt_lem_2.prop_fld_1688
  have hbase : ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_le_hyp_6734 : sc.T ≤ ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_13692 val_fld_2864]
  have hnum := CoreArithmeticNs958.core_arithmetic_le_lem_2102 sc hS.polynomial_rings_exists_lem_300 _ h_le_hyp_6734
  unfold MatrixLinearNs2814 convexMeasureDef_876
  refine ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_1682 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) hϖ
    (fun i => coreArithmeticDef_2740 (injAbsDef_2 i) (h_eq_hyp_5920 i)) (fun i => h_step_hyp_1538 (injAbsDef_2 i) (h_eq_hyp_5920 i))
    (fun i => h_eq_hyp_3054 (injAbsDef_2 i) (h_eq_hyp_5920 i))) 3) ?_
  push_cast
  linarith

end ArtinDedekindLSeries.Base.ConvexMeasureNs440
