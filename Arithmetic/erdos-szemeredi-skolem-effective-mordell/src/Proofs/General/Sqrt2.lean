module
public import Proofs.MvPolynomial.MvpolyPrimeSqrt

@[expose] public section

namespace aux_sym_5167.AuxNs191

theorem aux_lem_3735 : sqrtDef_24 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * auxDef_11119 d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have h_step_52667 : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [auxDef_11119]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have h_step_7800 : 26 ≤ ν := by rw [hν]; simp only [auxDef_11119]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have aux_sym_4074 : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have aux_sym_4289 : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have aux_sym_4735 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have aux_sym_2947 : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have aux_sym_3652 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right aux_sym_4289 (by positivity)
  have h_step_2949 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have aux_sym_5044 : 3 ≤ A := by omega
  have aux_sym_1012 : d + 2 ≤ A := by omega
  have h_step_7257 : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have h_step_27316 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_11514 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ aux_sym_5044
  have h_step_11410 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_40516 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_4225 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : auxDef_1964 2 d t = (auxDef_4531 2 d t ^ 2 + 1) * (auxDef_8466 2 d t + A ^ 8 + 1) + 2 * auxDef_4531 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have h_step_10197 : A ^ 8 + 1 ≤ auxDef_1964 2 d t := by
    have : auxDef_8466 2 d t + A ^ 8 + 1 ≤ (auxDef_4531 2 d t ^ 2 + 1) * (auxDef_8466 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h_step_1651 : (auxDef_4531 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ auxDef_1964 2 d t := by
    have : (auxDef_4531 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (auxDef_4531 2 d t ^ 2 + 1) * (auxDef_8466 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h_step_45154 : 2 * auxDef_4531 2 d t ^ 2 + 7 ≤ auxDef_1964 2 d t := by omega
  have h_step_53114 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have h_step_6280 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) aux_sym_1012
    rw [← pow_two] at this; omega
  have h_step_38756 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : auxDef_4531 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have aux_sym_4352 : 2 ≤ auxDef_4531 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have aux_sym_6142 : (0 : ℝ) < (auxDef_1964 2 d t : ℝ) := by exact_mod_cast (show 0 < auxDef_1964 2 d t by omega)
  have h_step_54209 : 4 * ((d : ℝ) + 2) / (auxDef_1964 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ auxDef_1964 2 d t by omega)) aux_sym_6142.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_step_53353 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [h_step_52667]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have h_step_38248 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast h_step_7800
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ h_step_38248
  have aux_sym_3898 : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (auxDef_1964 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have h_step_44835 : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (auxDef_4531 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans h_step_53114 (by omega), aux_sym_4735⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold auxDef_7718
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, h_step_45154, h_step_1651,
    le_trans h_step_38756 (by omega),
    aux_sym_4352, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast h_step_44835
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast aux_sym_3898

end aux_sym_5167.AuxNs191
