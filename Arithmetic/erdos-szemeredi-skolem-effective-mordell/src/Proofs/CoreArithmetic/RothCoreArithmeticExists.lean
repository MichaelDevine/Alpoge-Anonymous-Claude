module
public import Proofs.PolynomialRings.RothMvpolyPolySqrt

@[expose] public section

namespace Arithmetic2.Roth

theorem core_arithmetic_exists_lem_164 : IsSqrtExistsPred14 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * polynomialRingsDef_994 d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have h_eq_hyp_9204 : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [polynomialRingsDef_994]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have h_le_hyp_2120 : 26 ≤ ν := by rw [hν]; simp only [polynomialRingsDef_994]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have det_eq_lem_132 : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have artin_galois_eq_lem_3870 : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have val_fld_2826 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have val_fld_1674 : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have val_fld_2138 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right artin_galois_eq_lem_3870 (by positivity)
  have h_le_hyp_810 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have val_fld_2980 : 3 ≤ A := by omega
  have combinatoricsGraphDef_90 : d + 2 ≤ A := by omega
  have h_step_hyp_8266 : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have h_le_hyp_7634 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_3128 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ val_fld_2980
  have h_le_hyp_3098 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_11312 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_mem_hyp_370 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : polynomialRingsDef_190 2 d t = (polynomialRingsDef_418 2 d t ^ 2 + 1) * (polynomialRingsDef_770 2 d t + A ^ 8 + 1) + 2 * polynomialRingsDef_418 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have h_le_hyp_2760 : A ^ 8 + 1 ≤ polynomialRingsDef_190 2 d t := by
    have : polynomialRingsDef_770 2 d t + A ^ 8 + 1 ≤ (polynomialRingsDef_418 2 d t ^ 2 + 1) * (polynomialRingsDef_770 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h_le_hyp_464 : (polynomialRingsDef_418 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ polynomialRingsDef_190 2 d t := by
    have : (polynomialRingsDef_418 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (polynomialRingsDef_418 2 d t ^ 2 + 1) * (polynomialRingsDef_770 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h_le_hyp_12592 : 2 * polynomialRingsDef_418 2 d t ^ 2 + 7 ≤ polynomialRingsDef_190 2 d t := by omega
  have h_step_hyp_60008 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have h_le_hyp_1674 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) combinatoricsGraphDef_90
    rw [← pow_two] at this; omega
  have h_deg_hyp_16 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : polynomialRingsDef_418 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have norm_le_lem_480 : 2 ≤ polynomialRingsDef_418 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < (polynomialRingsDef_190 2 d t : ℝ) := by exact_mod_cast (show 0 < polynomialRingsDef_190 2 d t by omega)
  have h_le_hyp_14932 : 4 * ((d : ℝ) + 2) / (polynomialRingsDef_190 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ polynomialRingsDef_190 2 d t by omega)) core_arithmetic_exists_lem_758.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_step_hyp_60290 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [h_eq_hyp_9204]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have h_le_hyp_10708 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast h_le_hyp_2120
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ h_le_hyp_10708
  have val_fld_2332 : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (polynomialRingsDef_190 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have h_step_hyp_50636 : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (polynomialRingsDef_418 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans h_step_hyp_60008 (by omega), val_fld_2826⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold IsPolynomialRingsLePred118
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, h_le_hyp_12592, h_le_hyp_464,
    le_trans h_deg_hyp_16 (by omega),
    norm_le_lem_480, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast h_step_hyp_50636
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast val_fld_2332

end Arithmetic2.Roth
