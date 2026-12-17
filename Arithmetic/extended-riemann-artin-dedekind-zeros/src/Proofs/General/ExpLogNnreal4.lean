module

public import Proofs.General.LogNnrealDefs4

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ExpLogNs11

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem aux_lem_17838 {ω : AuxNs26} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.AuxNs397 Y ζ) (hζ : ζ ≤ ζ') : ω.AuxNs397 Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem le_of_nnreal_lem_96 {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ}
    (hE : aux_sym_6649 c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (h_step_7003 : (t : ℝ) ≤ h) :
    aux_sym_6649 c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.aux_sym_4140.1
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have h_step_42554 : 10 ≤ c := by omega
  have h_step_13241 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_39800 : 1 ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := h_step_39800.trans hE.aux_sym_10381
  have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have aux_sym_4939 : 1 ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have h_step_20833 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) h_step_20833)
    have aux_sym_5417 : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact aux_sym_5417.trans hE.aux_sym_10458
  have h_step_13293 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_step_13241
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have h_step_31412 : aux_sym_6649 c' Θ sc h η M :=
    { aux_sym_4140 := hE.aux_sym_4140
      aux_sym_2272 := hE.aux_sym_2272.trans h_step_13293
      fld_2017 := hE.fld_2017
      aux_sym_4805 := (pow_le_pow_right₀ h_step_36435 hcc).trans hE.aux_sym_4805
      fld_1990 := (pow_le_pow_right₀ h_step_36435 hcc).trans hE.fld_1990
      fld_1650 := hE.fld_1650
      thin := aux_lem_17838 hE.thin h_step_13293
      aux_sym_3345 := hE.aux_sym_3345
      fld_2759 := (pow_le_pow_right₀ h_step_36435 hcc).trans hE.fld_2759
      fld_1300 := (pow_le_pow_right₀ hΘ hcc).trans hE.fld_1300
      aux_sym_10381 := h_step_13241.trans hE.aux_sym_10381
      aux_sym_2731 := hE.aux_sym_2731
      fld_2681 := hE.fld_2681
      fld_1681 := hE.fld_1681.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      aux_sym_10458 := hE.aux_sym_10458
      log_fld_49 := hE.log_fld_49
      log_fld_55 := hE.log_fld_55
      fld_2507 := hE.fld_2507
      fld_2092 := (pow_le_pow_right₀ aux_sym_4939 hcc).trans hE.fld_2092 }
  refine ⟨h_step_31412, h_step_13241.trans ht, ?_, hE.aux_sym_2272.trans h_step_13293, (pow_le_pow_right₀ aux_sym_9572 h_step_42554).trans ht, ?_⟩
  · have aux_sym_9449 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T := zero_le_one.trans aux_sym_9572
    have h_step_41509 : (0 : ℝ) ≤ sc.G := zero_le_one.trans aux_sym_4939
    have hm1 : 1 ≤ max (h * sc.T) sc.G := h_step_36435.trans (le_max_left _ _)
    have aux_sym_8200 : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_7003 aux_sym_4786) h_step_41509
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) h_step_41509 (zero_le_one.trans hm1)
    have aux_sym_5406 : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg aux_sym_9449 h_step_41509) aux_sym_4786) aux_sym_8200 c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine aux_sym_5406.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨h_step_54988, _⟩ | ⟨h_step_54988, _⟩
    · rw [h_step_54988]; exact hE.fld_1990
    · rw [h_step_54988]; exact hE.fld_2092
  · have h1t : (1 : ℝ) ≤ t := h_step_39800.trans ht
    exact_mod_cast h1t

end aux_sym_10207.aux_sym_5838.ExpLogNs11
