module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs1800

theorem log_prop_of_exp_lem {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show AbelianHeightsNs136.IsCoreArithmeticLtPred22 f b k ≤ AbelianHeightsNs136.IsCoreArithmeticLtPred22 f a k
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
    rw [if_neg (by omega)]
  · intro j k coeff_ne_zero_of_val_lem
    have hf : f k ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have h_eq_hyp_3694 : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 h_eq_hyp_3694
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold TensorLiouvilleNs168.logDef_38
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem convex_measure_eq_lem_3460 {P : AbelianHeightsNs136} {m : ℕ} {k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m 0 k₁) (η : ℝ) :
    P.convex_measure_eq_lem_2594 0 η = fun _ _ => 0 := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra coeff_ne_zero_of_val_lem
    have := (hP.2.2.2 j (-1) coeff_ne_zero_of_val_lem).1
    omega
  · rfl

theorem log_le_lem_1442 (P : AbelianHeightsNs136) (h η : ℝ) : P.convex_measure_eq_lem_2594 h η = P.convex_measure_eq_lem_2594 (-h) η := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem convex_measure_le_lem_1000 {P : AbelianHeightsNs136} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 50)
    (hP : P.ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) : sumIntegralDef n (P.convex_measure_eq_lem_2594 h η) (P.convex_measure_eq_lem_2594 h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → sumIntegralDef n (P.convex_measure_eq_lem_2594 h' η) (P.convex_measure_eq_lem_2594 h' η) ≤ m := by
    intro h' hh'
    have hmono : sumIntegralDef n (P.convex_measure_eq_lem_2594 h' η) (P.convex_measure_eq_lem_2594 h' η) ≤
        sumIntegralDef (max n m) (P.convex_measure_eq_lem_2594 h' η) (P.convex_measure_eq_lem_2594 h' η) := by
      unfold sumIntegralDef
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (ConvexMeasureNs642.convex_measure_le_lem_3722 hh' hη h_le_hyp_6070 (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [log_le_lem_1442 P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [convex_measure_eq_lem_3460 hP η]
    simp [sumIntegralDef]
  · exact pos h hp

theorem card_le_of_zmod_lem_18 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → AbelianHeightsNs136} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 50)
    (ha : ∀ α, (a α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) (ζ : ∀ α, ZmodLogZmodStruct w sc q ((a α).convex_measure_eq_lem_2594 h η))
    (hζ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) (X : towerBound → ∀ _ : σ, ZMod q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  have h_step_hyp_22870 : ∀ α, (ζ α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
  have val_fld_5822 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have artin_galois_eq_lem_548 : ∀ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).finrank_abs_zmod_eq_lem _ (hBc.1 α))).2
    have e2 := convex_measure_le_lem_1000 (n := sc.n) (h := h) hη h_le_hyp_6070 (ha α)
    linarith
  rw [P]
  calc ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ConvexMeasureNs1800

theorem sqrt_card_le_lem_2 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : IsExpNeZeroPred η m g) (hε : 0 ≤ ε) (S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε lo U δ) :
    coreArithmeticDef_414 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have h_le_hyp_1548 : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η) := fun α =>
    ConvexMeasureNs1800.log_prop_of_exp_lem hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : towerBound → Box (fun _ : σ₀ => q), MatrixLinearNs1134 X
  · obtain ⟨X, hX⟩ := hX
    rw [matrix_linear_exists_lem_1344 _ X hX]
    have hn := S.st.sum_ne_zero_of_abs_lem X hX
    have hp := ConvexMeasureNs1800.card_le_of_zmod_lem_18 hT hη h_le_hyp_1548 ha S.st.ζ S.st.good X hX
    have hp' : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (S.st.ζ α).toConvexMeasureNs1988).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (S.st.ζ α).toConvexMeasureNs1988).Y X) +
        norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (S.st.ζ α).toConvexMeasureNs1988).Y X) := by
      unfold norm_integral_eq_of_measurable_lem
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : coreArithmeticDef_414 S.st.y = 0 := by
      unfold coreArithmeticDef_414
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
