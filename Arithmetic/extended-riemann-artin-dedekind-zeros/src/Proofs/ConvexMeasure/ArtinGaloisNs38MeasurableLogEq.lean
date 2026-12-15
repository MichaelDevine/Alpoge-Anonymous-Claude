module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice
public import Proofs.ConvexMeasure.ArtinGaloisNs38SumMem342
public import Proofs.ConvexMeasure.ConvexMeasureNs1836ConvexMeasure1094
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section CoreArithmeticNs3194

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurable_log_eq_lem_6 (P : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurable_prop_lem_18 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (artinGaloisDef_1022 (n := k) f h η r h β i) α j) := by
  have hc : Measurable (sumDef_150 (n := k) f h η β.1 j) := by
    have : sumDef_150 (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [sumDef_150, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurable_log_eq_lem_6 _ _ _ _
  have hb : Measurable (artinGaloisDef_1354 f h η β j) := measurable_log_eq_lem_6 _ _ _ _
  have h_step_hyp_40776 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal := by
    fun_prop
  have artin_galois_le_lem_3434 : Measurable (artinGaloisDef_1022 (n := k) f h η r h β i j) := by
    show Measurable fun μ => sumDef_150 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal * artinGaloisDef_1354 f h η β j μ
    exact hc.add (h_step_hyp_40776.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp artin_galois_le_lem_3434)).div_const Θ).sub_const _))

theorem convex_measure_le_lem_3900 (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem convex_measure_le_lem_672 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ : ℝ) ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem exp_le_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (zmodDef_38 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have mvpoly_poly_coeff_eq_lem_106 : zmodDef_38 p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.measurable_log_eq_lem (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : zmodDef_38 p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans mvpoly_poly_coeff_eq_lem_106
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem exp_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (zmodDef_38 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (exp_le_of_prime_lem_2 p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem sum_mem_of_prime_lem_34 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (matrix_linear_eq_lem_14132 : k ≤ n) :
    ∑ α ∈ Finset.range D, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α)
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, IsArtinGaloisNeZeroPred36 β₀ η k (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => ConvexMeasureNs1836.convex_measure_prop_lem_1518 f h_le_hyp_860 hβ₀ hh hη hr hk β i hD h_eq_hyp_2760 n matrix_linear_eq_lem_14132 α⟩
  classical
  have h_step_hyp_47430 : MeasurableSet (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) := by unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j) μ : ℝ) -
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have h_eq_hyp_4572 : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) = if μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, hμ]
  have val_fld_1424 : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := convex_measure_le_lem_3900 D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j μ
    have hb := convex_measure_le_lem_672 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, h_eq_hyp_4572]
    split_ifs <;> nlinarith
  have h_measurable_hyp_110 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurable_prop_lem_18 (h := h) (η := η) f β i D (64 * k) α j).indicator h_step_hyp_47430)
    have h2 := ((measurable_log_eq_lem_6 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j).indicator h_step_hyp_47430)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have h_step_hyp_23536 : ∀ α j, Integrable (F α j) (zmodDef_38 p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (h_measurable_hyp_110 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (val_fld_1424 α j μ).1]; exact (val_fld_1424 α j μ).2)
  have matrix_linear_exists_lem_288 : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (ConvexMeasureNs1836.sum_mem_lem_1198 f h_le_hyp_860 hβ₀ hh hη hr hk β i hD h_eq_hyp_2760 n matrix_linear_eq_lem_14132 hj μ)
    simp only [F, h_eq_hyp_4572]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := exp_le_of_prime_lem_4 (h := h) (β₀ := β₀) p hh hβ₀
  have h_step_hyp_53330 : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂zmodDef_38 p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have h_integrable_hyp_38 : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (zmodDef_38 p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => h_step_hyp_23536 α j) h_integrable_hyp_38 (matrix_linear_exists_lem_288 j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α)
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂zmodDef_38 p := by
          simp only [AnalyticZeroFree.Cone.finrankSubmoduleLogDef]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => h_step_hyp_23536 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => h_step_hyp_53330 j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem exp_sum_le_lem_34 (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem sum_mem_lem_1732 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D) (n : ℕ) (matrix_linear_eq_lem_14132 : k ≤ n) :
    ∑ α ∈ Finset.range D, expSumIntegralDef (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) η n 0
          (artinGaloisDef_898 β₀ η) + 4 * k := by
  classical
  have h_le_hyp_2570 : ∀ α, 0 ≤ AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) η n 0 (artinGaloisDef_898 β₀ η) := by
    intro α
    unfold AbelianHeightsNs136.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, expSumIntegralDef (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [expSumIntegralDef, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => h_le_hyp_2570 α
    linarith
  have hst : ∀ α, expSumIntegralDef (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) η n 0 (artinGaloisDef_898 β₀ η) := fun α =>
    convex_measure_eq_lem_502 _ hh hη hβ n fun j k' coeff_ne_zero_of_val_lem => by
      refine (ConvexMeasureNs1836.convex_measure_prop_lem_1518 f h_le_hyp_860 hβ₀ hh hη hr hk β i hD h_eq_hyp_2760 n matrix_linear_eq_lem_14132 α).2 k' fun h0 => coeff_ne_zero_of_val_lem ?_
      simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    supp_coeff_le_of_mvpoly_poly_lem_80 _ (measurable_prop_lem_18 (h := h) (η := η) f β i D (64 * k) α j) (convex_measure_le_lem_3900 _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    supp_coeff_le_of_mvpoly_poly_lem_80 _ (measurable_log_eq_lem_6 _ h η j) (convex_measure_le_lem_672 _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have h_step_hyp_15650 : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have matrix_linear_exists_lem_288 := ConvexMeasureNs1836.log_card_sum_le_lem_2 f h_le_hyp_860 hβ₀ hh hη hr hk β i hD h_eq_hyp_2760 n matrix_linear_eq_lem_14132 hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [exp_sum_le_lem_34 hh]
  have h_eq_hyp_1590 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, expSumIntegralDef (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [expSumIntegralDef]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => h_step_hyp_15650 j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, expSumIntegralDef (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [expSumIntegralDef]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, expSumIntegralDef (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 core_arithmetic_exists_lem_758
        linarith

end CoreArithmeticNs3194

end ArtinDedekindLSeries.ArtinGaloisNs38
