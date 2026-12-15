module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs130

theorem core_arithmetic_prop_lem_3920 {η β : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hβ : β ≤ 1 / 20) {k : ℤ} (hk : IsExpLtPred6 η β k) :
    IsExpLePred24 η k := by
  obtain ⟨h1, h2⟩ := hk
  have hm : 49 / 50 ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hp : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add]
    simp
  have e1 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB := Real.exp_pos η
  have hC := Real.exp_pos (k * η)
  refine ⟨?_, ?_⟩
  · have hA' : 133 / 100 ≤ Real.exp ((k + 1) * η) := by linarith
    have := mul_le_mul hA' hm (by norm_num) (Real.exp_pos _).le
    rw [e1]
    linarith
  · have hE : Real.exp η ≤ 50 / 49 := by nlinarith
    have hC' : Real.exp (k * η) ≤ 147 / 100 := by linarith
    have := mul_le_mul hC' hE hB.le (by norm_num)
    rw [e2]
    linarith

theorem core_arithmetic_le_lem_4042 {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) (k : ℤ) :
    (coreArithmeticDef_2620 η m i j k : ℝ) ≤ m * ((coreArithmeticDef_2620 η m i j k : ℝ) - coreArithmeticDef_2620 η m i (j + 1) k) := by
  unfold coreArithmeticDef_2620 CoreArithmeticNs130.artinGaloisDef_26
  split_ifs with hk
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have e1 : ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) / m = ((i : ℝ) + j) / m + 1 / m := by
      push_cast
      ring
    rw [e1]
    set t := ((i : ℝ) + j) / m with ht
    have matrix_linear_exists_lem_1318 : 0 ≤ t := div_nonneg (by positivity) hm0.le
    have hu : (m : ℝ) * (1 / m) = 1 := by field_simp
    have hu0 : 0 < 1 / (m : ℝ) := by positivity
    rcases le_total (1 - t) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]
      simp
    · rcases le_total (1 - (t + 1 / m)) 0 with h2 | h2
      · rw [max_eq_left h1, max_eq_right h2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') h1]
      · rw [max_eq_left h1, max_eq_left h2,
          show 1 - t - (1 - (t + 1 / (m : ℝ))) = 1 / m by ring, hu]
        linarith
  · simp

theorem core_arithmetic_le_lem_1008 {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (m i j : ℕ) (k : ℤ) :
    coreArithmeticDef_2620 η m i j k ≤ primePrimeDef_36 m η k₀ i j k := by
  unfold coreArithmeticDef_2620
  split_ifs with hk
  · obtain ⟨h1, h2⟩ := hk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := by
      have hpos : 0 < (k : ℝ) * η := by
        rw [← Real.exp_lt_exp, Real.exp_zero]
        linarith
      have : (0 : ℝ) ≤ k := by
        by_contra hc
        push_neg at hc
        nlinarith
      exact_mod_cast this
    have hlt : k < ⌈Real.log 2 / η⌉ := by
      have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
      have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
      have h5 := Int.le_ceil (Real.log 2 / η)
      have core_arithmetic_eq_lem_23628 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by
        push_cast
        linarith
      have h7 : k + 1 < ⌈Real.log 2 / η⌉ := by exact_mod_cast core_arithmetic_eq_lem_23628
      omega
    unfold CoreArithmeticNs130.primePrimeDef_36
    rw [if_pos ⟨core_arithmetic_exists_lem_758, hlt⟩]
  · exact zero_le

theorem core_arithmetic_eq_zero_lem_414 {η : ℝ} {k : ℤ} (hk : ¬ IsExpLePred24 η k) (m i j : ℕ) : coreArithmeticDef_2620 η m i j k = 0 := by
  simp [coreArithmeticDef_2620, hk]

theorem core_arithmetic_eq_lem_12038 {η : ℝ} {k : ℤ} (hk : IsExpLePred24 η k) (m i j : ℕ) : coreArithmeticDef_2620 η m i j k = artinGaloisDef_26 m i j k := by
  simp [coreArithmeticDef_2620, hk]

end ArtinDedekindLSeries.Base
