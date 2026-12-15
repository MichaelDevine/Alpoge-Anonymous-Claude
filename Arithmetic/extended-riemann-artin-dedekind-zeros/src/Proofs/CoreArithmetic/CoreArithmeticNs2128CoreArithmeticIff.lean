module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.CoreArithmeticNs2128

open AnalyticZeroFree PlacedTensorLiouville ArtinDedekindLSeries.CutOutInWeight

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem core_arithmetic_iff_of_exp_lem (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ IsExpAbsLePred6 h η k₀ ↔ IsSumLePred60 η k₀ k := by
  have matrix_linear_eq_lem_5150 : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold IsExpAbsLePred6 IsSumLePred60
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [matrix_linear_eq_lem_5150 hk']
    · by_contra hk
      have hk' : (logDef_50 η : ℝ) ≤ k := by exact_mod_cast (by omega : logDef_50 η ≤ k)
      linarith [matrix_linear_eq_lem_5150 hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [matrix_linear_eq_lem_5150 this]
    · have : (k : ℝ) + 1 ≤ logDef_50 η := by exact_mod_cast (by omega : k + 1 ≤ logDef_50 η)
      linarith [matrix_linear_eq_lem_5150 this]

theorem core_arithmetic_le_lem_6768 (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ 1 := by
  unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem core_arithmetic_le_lem_544 (hN : CombinatoricsGraphNs h η β r k₀) {b : ℝ} (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    convexMeasureDef_574 h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hden : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ convexMeasureDef_756 h * b := mul_nonneg ha.le polynomial_rings_eq_lem_496
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold convexMeasureDef_574
  set M := max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) with hM
  have prop_fld_1538 : 0 ≤ M := le_max_left _ _
  have h_le_hyp_1858 : M ≤ convexMeasureDef_756 h * b :=
    max_le hab (by linarith [min_le_left (convexMeasureDef_756 h * b) μ, min_le_right (convexMeasureDef_756 h * b) μ])
  have h1 : M * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ convexMeasureDef_756 h * b * ((convexMeasureDef_68 β r : ℝ) / 2) :=
    calc M * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ M * ((convexMeasureDef_68 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
      _ ≤ convexMeasureDef_756 h * b * ((convexMeasureDef_68 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right h_le_hyp_1858 (by positivity)
  have h2 : convexMeasureDef_756 h * b * (3 * r + 2 * convexMeasureDef_68 β r) ≤ convexMeasureDef_756 h * (3 * r + 2 * convexMeasureDef_68 β r) := by
    have hb' : convexMeasureDef_756 h * b ≤ convexMeasureDef_756 h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ convexMeasureDef_756 h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem core_arithmetic_le_lem_5818 (hN : CombinatoricsGraphNs h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have val_fld_128 : 10 * η ≤ 1 / 200 := by linarith [hN.prop_fld_1322, hN.prop_fld_1198]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hb1 : (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast core_arithmetic_le_lem_6768 i j k
  unfold MatrixLinearNs2128
  split_ifs with hI hW hj
  · unfold convexMeasureDef_896
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [core_arithmetic_le_lem_544 hN (NNReal.coe_nonneg (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k)) hb1 l (polynomial_rings_eq_lem_5404 h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (convexMeasureDef_276 β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.val_fld_5168.le h_ne_zero_hyp_844]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem core_arithmetic_le_lem_2360 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) (j : ℕ)
    (μ : ℝ) : IsExpPrimeLePred h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r * IsConvexMeasureLtPred18 h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_lt_hyp_184 : (0 : ℝ) < convexMeasureDef_276 β r := by rw [hρ]; positivity
  have h_step_hyp_53030 : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := mul_pos ha h_lt_hyp_184
  have h_lt_hyp_1244 : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by nlinarith
  have h_lt_hyp_296 : 0 < 30 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.mp l.isLt
  have h_step_hyp_7150 := convex_measure_prop_lem_808 hN i hl
  unfold IsExpPrimeLePred IsConvexMeasureLtPred18 AbelianHeightsNs136.convex_measure_eq_lem_2594
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have schemes_curves_mem_lem_272 : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have core_arithmetic_eq_lem_1694 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right schemes_curves_mem_lem_272 hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log h_step_hyp_31348, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log h_step_hyp_31348, div_le_iff₀ hh] at he
      linarith
    have h_le_hyp_860 : μ ∈ IsExpAbsLePred6 h η k₀ ↔ IsSumLePred60 η k₀ k := core_arithmetic_iff_of_exp_lem hh hη h1 h2
    by_cases h_step_hyp_29518 : j < r ∧ IsSumLePred60 η k₀ k
    · rw [if_pos h_step_hyp_29518, if_pos h_step_hyp_29518.1, Set.indicator_apply, if_pos (h_le_hyp_860.2 h_step_hyp_29518.2)]
      have hP := core_arithmetic_le_lem_5818 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP h_lt_hyp_1244.le
      have h_step_hyp_30752 : (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r : ℝ) = 3 * convexMeasureDef_756 h * convexMeasureDef_276 β r := by
        unfold convexMeasureDef_648
        rw [Real.coe_toNNReal _ h_step_hyp_53030.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [h_step_hyp_30752, Real.coe_toNNReal _ h_lt_hyp_1244.le, Real.coe_toNNReal _ h_lt_hyp_296.le]
      nlinarith [hm]
    · have hP0 : MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        obtain ⟨hk₁, hk₂⟩ := h_step_hyp_7150.2.2.2 j k coeff_ne_zero_of_val_lem
        by_cases hj : j < r
        · exact h_step_hyp_29518 ⟨hj, hk₁, hk₂⟩
        · exact coeff_ne_zero_of_val_lem (h_step_hyp_7150.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (IsExpAbsLePred6 h η k₀).indicator
          (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => h_step_hyp_29518 ⟨hj, h_le_hyp_860.1 hm⟩)]
        · rfl
      rw [if_neg h_step_hyp_29518, hP0, hI0]
      simp
  · have hI0 : (if j < r then (IsExpAbsLePred6 h η k₀).indicator
        (fun _ => Real.toNNReal (30 * convexMeasureDef_756 h * convexMeasureDef_276 β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.CoreArithmeticNs2128
