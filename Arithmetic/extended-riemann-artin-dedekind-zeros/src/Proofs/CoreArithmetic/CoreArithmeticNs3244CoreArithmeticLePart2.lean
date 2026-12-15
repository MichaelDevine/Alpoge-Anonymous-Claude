module

public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open ArtinDedekindLSeries.CutOutInWeight

theorem core_arithmetic_le_lem_2038 (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := by
  unfold convexMeasureDef_68
  exact Nat.le_ceil _

theorem core_arithmetic_le_lem_2656 {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * convexMeasureDef_68 β r := by
  have h1 := (div_le_iff₀ hβ).1 (core_arithmetic_le_lem_2038 β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem core_arithmetic_le_lem_3684 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : convexMeasureDef_756 h * (1 + β) ≤ μ ∨ μ ≤ convexMeasureDef_756 h * (1 - β / 2)) :
    3 * convexMeasureDef_756 h * ((r : ℝ) * b + convexMeasureDef_68 β r * b / 2) +
        max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * convexMeasureDef_68 β r * convexMeasureDef_756 h := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have h_eq_hyp_2206 := core_arithmetic_le_lem_2656 hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := convexMeasureDef_756 h
  set r' := (convexMeasureDef_68 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have val_fld_2864 : 0 ≤ T := le_max_left _ _
  have h_mem_hyp_1354 : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have h_eq_hyp_6100 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT val_fld_2864
      rw [hT', zero_mul, add_zero]
      have linear_recurrence_eq_lem_486 : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' h_ne_zero_hyp_844]
      have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem core_arithmetic_le_lem_2744 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : convexMeasureDef_756 h * (1 + β) ≤ μ ∨ μ ≤ convexMeasureDef_756 h * (1 - β / 2)) :
    convexMeasureDef_574 h β r b (r * b) l μ ≤ IsNormLtPred4 β r := by
  have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_lt_hyp_184 : 0 < (convexMeasureDef_276 β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
    linarith
  have hN := core_arithmetic_le_lem_3684 (r := r) hh hβ hβ' hb1 l hμ
  unfold convexMeasureDef_574 IsNormLtPred4
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * convexMeasureDef_756 h * ((r : ℝ) * b + convexMeasureDef_68 β r * b / 2) +
        max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) * ((convexMeasureDef_68 β r : ℝ) / 2 - l)) * (3 * convexMeasureDef_276 β r) ≤
      (2 - β / 2) * convexMeasureDef_68 β r * convexMeasureDef_756 h * (3 * convexMeasureDef_276 β r) := by nlinarith
  linarith

theorem core_arithmetic_le_lem_378 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : IsExpLePred8 h η β k) :
    CoreArithmeticNs130.IsExpLtPred6 η β k ∧ 0 ≤ k ∧ k < logDef_50 η := by
  obtain ⟨h1, h2⟩ := hI
  unfold convexMeasureDef_756 at h1 h2
  unfold polynomial_rings_eq_lem_5404 at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have matrix_linear_eq_lem_9940 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (logDef_50 η : ℤ) := by
      unfold logDef_50
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem core_arithmetic_le_lem_5674 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (h_le_hyp_5230 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ IsExpLePred8 h η β k) :
    convexMeasureDef_756 h * (1 + β) ≤ polynomial_rings_eq_lem_5404 h η k ∨ polynomial_rings_eq_lem_5404 h η k ≤ convexMeasureDef_756 h * (1 - β / 2) := by
  unfold IsExpLePred8 at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
    have matrix_linear_eq_lem_5150 : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : polynomial_rings_eq_lem_5404 h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold polynomial_rings_eq_lem_5404
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ convexMeasureDef_756 h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ convexMeasureDef_756 h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 matrix_linear_eq_lem_5150 (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem core_arithmetic_le_lem_3680 (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ IsNormLtPred4 β r := by
  unfold IsNormLtPred4
  apply div_nonneg
  · have : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem abs_le_lem_2004 {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem core_arithmetic_prop_lem_1284 {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (h_le_hyp_5230 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136}
    (hle : ∀ α j k, h_step_hyp_58240 α j k ≤ 1) (heq : ∀ α j k, CoreArithmeticNs130.IsExpLtPred6 η β k → h_step_hyp_58240 α j k = CoreArithmeticNs130.artinGaloisDef_26 r α.2 j k)
    (x : ArtinGaloisNs1314 Φ β r) (j : ℕ) (k : ℤ) :
    convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x j k - (IsNormLtPred4 β r).toNNReal = convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [convexMeasureDef_426, convexMeasureDef_726, convexMeasureDef_896, convexMeasureDef_854, CoreArithmeticNs3006]
  split_ifs with hI
  · rw [heq _ _ _ (core_arithmetic_le_lem_378 hh hη hβ' hI).1, abs_le_lem_2004 (core_arithmetic_le_lem_3680 β hβ' r)]
    simp [CoreArithmeticNs130.artinGaloisDef_26]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((h_step_hyp_58240 x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := core_arithmetic_le_lem_2744 (r := r) hh hβ hβ' hr hb x.2 (core_arithmetic_le_lem_5674 hh hη h_le_hyp_5230 hβ' hI)
    simpa using this

theorem core_arithmetic_prop_lem_1148 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : ArtinGaloisNs1314 Φ β r) (j : ℕ) (k : ℤ) :
    convexMeasureDef_86 (β := β) h η k₀ x j k - (IsNormLtPred4 β r).toNNReal = convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [convexMeasureDef_86, MatrixLinearNs2128, convexMeasureDef_896, convexMeasureDef_854, CoreArithmeticNs3006]
  split_ifs with hI hW hj
  · obtain ⟨-, core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := core_arithmetic_le_lem_378 hh hη hβ' hI
    have hom : CoreArithmeticNs130.primePrimeDef_36 r η k₀ x.1.2 j k = CoreArithmeticNs130.artinGaloisDef_26 r x.1.2 j k := by
      have h_le_hyp_3308 : k < ⌈Real.log 2 / η⌉ := schemes_curves_mem_lem_272
      unfold CoreArithmeticNs130.primePrimeDef_36
      simp [core_arithmetic_exists_lem_758, h_le_hyp_3308]
    rw [hom, abs_le_lem_2004 (core_arithmetic_le_lem_3680 β hβ' r)]
    simp [CoreArithmeticNs130.artinGaloisDef_26]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold IsNormLtPred4
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
