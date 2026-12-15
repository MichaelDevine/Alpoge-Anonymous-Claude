module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.MatrixLinear.CoreArithmeticNs2200MatrixLinearCard
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConeConvexMeasureNs2250
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1640LogLe236
public import Proofs.MatrixLinear.AnalyticZeroFreeZmodEq1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1348DerivNormEventually
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeMatrixLinearEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem log_lt_lem_56 (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    convexMeasureDef_770 h η (convexMeasureDef_650 A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, ↓reduceIte, convexMeasureDef_650, convexMeasureDef_692, AbelianHeightsNs136.IsCoreArithmeticLtPred22]

theorem log_eq_zero_lem_22 (P : σ → AbelianHeightsNs136) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : convexMeasureDef_770 h η P α j μ = 0 := by
  simp [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594, not_lt.2 hμ]

theorem log_lt_lem_42 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ - CombinatoricsGraphPairNs.val_exists_lem h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ := by
  simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, ↓reduceIte, convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8, CombinatoricsGraphPairNs.up, Equiv.symm_apply_apply]

theorem log_lt_lem (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ + CombinatoricsGraphPairNs.val_exists_lem h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ := by
  simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, ↓reduceIte, convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8, CombinatoricsGraphPairNs.lo, Equiv.symm_apply_apply]
  rfl


theorem log_exp_le_lem_198 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log h_step_hyp_31348] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log h_step_hyp_31348, div_le_iff₀ hh] at this
    linarith

theorem integral_le_of_measurable_sum_lem {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (h_le_hyp_1782 : H * Real.exp (-η) < μ) (h_step_hyp_49376 : μ ≤ H)
    (h_le_hyp_5680 : H ≤ 1.9 * h) (val_fld_4140 : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have h_le_hyp_11608 : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_not_hyp_54 : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h_ne_zero_hyp_280 : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) h_le_hyp_11608.le
  · rw [div_le_iff₀ h_le_hyp_11608]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem log_exp_le_lem_178 {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have h_lt_hyp_462 : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have hh : 0 < h := lt_of_lt_of_le h_lt_hyp_462 hH.matrix_linear_le_lem_810
  have hη := hH.val_fld_6058
  obtain ⟨hb1, hb2⟩ := log_exp_le_lem_198 hh hη hμ
  rw [← hκ] at hb1 hb2
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h0
    have := hH.ideal_prime_card_le_lem_2
    rw [h0] at this
    norm_num at this
  have coeff_ne_zero_of_val_lem : convexMeasureDef_650 A f (e.up π) j κ ≠ 0 := by
    simp only [convexMeasureDef_650, convexMeasureDef_692, AbelianHeightsNs136.IsCoreArithmeticLtPred22, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact h_ne_zero_hyp_1368
  obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := (hH.ok (e.up π)).2.2.2 j κ coeff_ne_zero_of_val_lem
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.val_le_lem_24 _ _)
  have h_le_hyp_568 : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.prop_fld_644 core_arithmetic_exists_lem_758
  have h_le_hyp_3308 : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast schemes_curves_mem_lem_272
  have h_exp_le_hyp_80 : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg h_le_hyp_568 hη.le)
  have h_exp_le_hyp_34 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_le_hyp_3308 hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem abs_le_lem_1982 {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) - Cone.IsCardLePred66 k (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) - Cone.IsCardLePred66 k (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)))) j μ ≠ convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_lt_hyp_462 : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have matrix_linear_exists_lem_1318 : t ≠ 0 := ne_of_gt hH.convex_measure_le_lem_750
  have h_le_hyp_14512 : 0 ≤ η / 4 := by linarith [hH.val_fld_6058]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.IsCardLePred66]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [log_eq_zero_lem_22 _ hμ, h_le_hyp_14512]
  rw [log_lt_lem_42 e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_step_hyp_7726, h_step_hyp_55642, h_le_hyp_5680, h_step_hyp_18354, h_step_hyp_53578⟩ := log_exp_le_lem_178 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_step_hyp_47006
    have h_ne_zero_hyp_1368 : A ≠ 0 := by
      intro h0
      have := hH.ideal_prime_card_le_lem_2
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.ideal_prime_card_le_lem_2
    have hX : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ = A := by
      rw [log_lt_lem_56 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ = 0 := by
      rw [log_lt_lem_56 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have coeff_ne_zero_of_val_lem : ¬ (t * A = t * 0) := by simp [matrix_linear_exists_lem_1318, h_ne_zero_hyp_1368]
    rw [if_neg coeff_ne_zero_of_val_lem]
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by have := hH.artin_galois_le_lem_1336; exact_mod_cast (by omega : 0 < k)
    have val_fld_4140 := hH.log_abs_sum_mem_lem_4
    have h_le_hyp_7998 := hH.convex_measure_le_lem_2478
    have hh : 0 < h := lt_of_lt_of_le h_lt_hyp_462 hH.matrix_linear_le_lem_810
    have h_coeff_eq_hyp_48 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_log_abs_le_hyp_4 : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, h_coeff_eq_hyp_48, NNReal.coe_mul, div_le_iff₀ core_arithmetic_exists_lem_758]
      nlinarith
    have h_step_hyp_25648 : ((CombinatoricsGraphPairNs.val_exists_lem h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [CombinatoricsGraphPairNs.val_exists_lem, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have h_le_hyp_3538 : CombinatoricsGraphPairNs.val_exists_lem h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, h_step_hyp_25648, div_le_iff₀ (by linarith)]
      nlinarith
    have zmodDef_48 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - CombinatoricsGraphPairNs.val_exists_lem h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub h_log_abs_le_hyp_4, NNReal.coe_sub h_le_hyp_3538, h_coeff_eq_hyp_48, h_step_hyp_25648, NNReal.coe_inv, NNReal.coe_mul, val_fld_4140]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := integral_le_of_measurable_sum_lem hh hH.val_fld_6058 h_step_hyp_18354 h_step_hyp_53578 h_le_hyp_5680 h_le_hyp_7998
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [zmodDef_48, abs_of_nonneg hg0]
    exact hg1
  · have heq : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ = convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ := by
      rw [log_lt_lem_56 A f hμ, log_lt_lem_56 A f hμ]
      congr 1
      have matrix_linear_eq_lem_8968 := hH.CombinatoricsGraphNs350 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 matrix_linear_eq_lem_8968.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, matrix_linear_exists_lem_1318, h_le_hyp_14512]

theorem abs_le_lem_92 {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) + Cone.IsCardLePred66 k (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) + Cone.IsCardLePred66 k (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π))
        (t • convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π)))) j μ ≠ convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_lt_hyp_462 : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have matrix_linear_exists_lem_1318 : t ≠ 0 := ne_of_gt hH.convex_measure_le_lem_750
  have h_le_hyp_14512 : 0 ≤ η / 4 := by linarith [hH.val_fld_6058]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.IsCardLePred66]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [log_eq_zero_lem_22 _ hμ, h_le_hyp_14512]
  rw [log_lt_lem e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_step_hyp_7726, h_step_hyp_55642, h_le_hyp_5680, h_step_hyp_18354, h_step_hyp_53578⟩ := log_exp_le_lem_178 hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_step_hyp_47006
    have h_ne_zero_hyp_1368 : A ≠ 0 := by
      intro h0
      have := hH.ideal_prime_card_le_lem_2
      rw [h0] at this
      norm_num at this
    have hX : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ = A := by
      rw [log_lt_lem_56 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ = 0 := by
      rw [log_lt_lem_56 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have coeff_ne_zero_of_val_lem : ¬ (t * A = t * 0) := by simp [matrix_linear_exists_lem_1318, h_ne_zero_hyp_1368]
    rw [if_neg coeff_ne_zero_of_val_lem]
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by have := hH.artin_galois_le_lem_1336; exact_mod_cast (by omega : 0 < k)
    have val_fld_4140 := hH.log_abs_sum_mem_lem_4
    have h_le_hyp_7998 := hH.convex_measure_le_lem_2478
    have hh : 0 < h := lt_of_lt_of_le h_lt_hyp_462 hH.matrix_linear_le_lem_810
    have h_coeff_eq_hyp_48 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_step_hyp_25648 : ((CombinatoricsGraphPairNs.val_exists_lem h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [CombinatoricsGraphPairNs.val_exists_lem, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have zmodDef_48 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + CombinatoricsGraphPairNs.val_exists_lem h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, h_coeff_eq_hyp_48, h_step_hyp_25648, NNReal.coe_inv, NNReal.coe_mul, val_fld_4140]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := integral_le_of_measurable_sum_lem hh hH.val_fld_6058 h_step_hyp_18354 h_step_hyp_53578 h_le_hyp_5680 h_le_hyp_7998
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [zmodDef_48, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.up π) j μ = convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e.lo π) j μ := by
      rw [log_lt_lem_56 A f hμ, log_lt_lem_56 A f hμ]
      congr 1
      have matrix_linear_eq_lem_8968 := hH.CombinatoricsGraphNs350 π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 matrix_linear_eq_lem_8968.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, matrix_linear_exists_lem_1318, h_le_hyp_14512]

end ArtinDedekindLSeries.ConvexMeasureNs1038
