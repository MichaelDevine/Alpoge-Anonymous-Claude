module
public import Proofs.Topology.ZmodFilterLog6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs259

theorem aux_lem_33029 {η β : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hβ : β ≤ 1 / 20) {k : ℤ} (hk : expDef_28 η β k) :
    expDef_75 η k := by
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

theorem aux_le_lem_6179 {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) (k : ℤ) :
    (auxDef_12788 η m i j k : ℝ) ≤ m * ((auxDef_12788 η m i j k : ℝ) - auxDef_12788 η m i (j + 1) k) := by
  unfold auxDef_12788 AuxNs259.aux_sym_165
  split_ifs with hk
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have e1 : ((i : ℝ) + ((j + 1 : ℕ) : ℝ)) / m = ((i : ℝ) + j) / m + 1 / m := by
      push_cast
      ring
    rw [e1]
    set t := ((i : ℝ) + j) / m with ht
    have aux_sym_9449 : 0 ≤ t := div_nonneg (by positivity) hm0.le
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

theorem aux_le_lem_1429 {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (m i j : ℕ) (k : ℤ) :
    auxDef_12788 η m i j k ≤ auxDef_13334 m η k₀ i j k := by
  unfold auxDef_12788
  split_ifs with hk
  · obtain ⟨h1, h2⟩ := hk
    have aux_sym_6142 : 0 ≤ k := by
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
      have aux_sym_10106 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by
        push_cast
        linarith
      have h7 : k + 1 < ⌈Real.log 2 / η⌉ := by exact_mod_cast aux_sym_10106
      omega
    unfold AuxNs259.auxDef_13334
    rw [if_pos ⟨aux_sym_6142, hlt⟩]
  · exact zero_le

theorem aux_eq_zero_lem_827 {η : ℝ} {k : ℤ} (hk : ¬ expDef_75 η k) (m i j : ℕ) : auxDef_12788 η m i j k = 0 := by
  simp [auxDef_12788, hk]

theorem aux_eq_lem_7735 {η : ℝ} {k : ℤ} (hk : expDef_75 η k) (m i j : ℕ) : auxDef_12788 η m i j k = aux_sym_165 m i j k := by
  simp [auxDef_12788, hk]

end aux_sym_10207.Base
