module
public import Proofs.ConvexMeasure.CutOutInWeightLogExpLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs1488

private theorem convex_measure_le_lem_3310 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem log_exp_le_lem_78 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have matrix_linear_eq_lem_5150 : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [matrix_linear_eq_lem_5150, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [matrix_linear_eq_lem_5150, div_le_iff₀ hh] at h1
    linarith

private theorem log_eq_zero_lem {h η μ : ℝ} {ω : AbelianHeightsNs136} (hoff : ∀ j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := log_exp_le_lem_78 hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem convex_measure_eq_zero_lem_1128 {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : convexMeasureDef_574 h β r 0 0 l m = 0 := by
  unfold convexMeasureDef_574
  have hz : max 0 (6 * min (convexMeasureDef_756 h * 0) m - 3 * convexMeasureDef_756 h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem abs_eq_lem_1096 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136}
    (hN : CombinatoricsGraphNs h η β r k₀) (hle : ∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (convexMeasureDef_68 β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ : ℝ≥0) *
        (convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η) l j μ : ℝ) -
      ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 (α, l)).convex_measure_eq_lem_2594 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hρ : (0 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_40776 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [h_step_hyp_40776, inv_mul_eq_div]
  by_cases core_arithmetic_prop_lem_2620 : μ ∈ IsAbsLePred30 (convexMeasureDef_756 h) ∧ μ ≤ 3 * convexMeasureDef_756 h
  · exact abs_le_lem_946 hN (fun j k => (hle α j k).trans (convex_measure_le_lem_3310 r η k₀ α.2 j k)) l j core_arithmetic_prop_lem_2620.1 core_arithmetic_prop_lem_2620.2
  have h_step_hyp_49128 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply core_arithmetic_prop_lem_2620
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * convexMeasureDef_756 h ≤ μ
      rw [h_step_hyp_49128, convexMeasureDef_756]
      linarith
    · rw [convexMeasureDef_756]
      linarith
  have hK : ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 (α, l)).convex_measure_eq_lem_2594 h η j μ : ℝ) = 0 := by
    show ((convexMeasureDef_896 h η β r (h_step_hyp_58240 α) (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) l).convex_measure_eq_lem_2594 h η j μ : ℝ) = 0
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs with hμ
    · have h0 := log_eq_zero_lem (hoff α) hh hη hμ hout j
      have hm : 0 < polynomial_rings_eq_lem_5404 h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold polynomial_rings_eq_lem_5404; positivity
      simp only [convexMeasureDef_896, h0, mul_zero, NNReal.coe_zero]
      rw [convex_measure_eq_zero_lem_1128 _ hm]
      simp
    · simp
  have hT : (convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ IsAbsLePred30 (convexMeasureDef_756 h)
    · have h_lt_hyp_974 : 3 * convexMeasureDef_756 h < μ := by
        by_contra hc
        exact core_arithmetic_prop_lem_2620 ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η j μ = 0 := by
        unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
        rw [if_pos hμ]
        exact log_eq_zero_lem (hoff α) hh hη hμ hout j
      have h_deriv_hyp_28 : AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η j μ = 0 := by
        unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
        rw [if_pos hμ]
        simp only [log_eq_zero_lem (hoff α) hh hη hμ hout j, mul_zero]
      have hg : matrixLinearDef_1192 (convexMeasureDef_756 h) ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η) j μ = 0 := by
        unfold matrixLinearDef_1192
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [convexMeasureDef_196, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, h_deriv_hyp_28]
      simp
    · simp [convexMeasureDef_196, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
