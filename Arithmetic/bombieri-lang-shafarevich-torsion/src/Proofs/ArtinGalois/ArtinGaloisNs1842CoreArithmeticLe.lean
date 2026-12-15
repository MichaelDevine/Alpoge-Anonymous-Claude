import Mathlib
import Proofs.CoreArithmetic.CCoreArithmeticEqPart9
import Proofs.ArtinGalois.MatrixLinearNs610Abs436
import Proofs.CoreArithmetic.MatrixLinearNs610AbsLe1250
import Proofs.MatrixLinear.MatrixLinearNs610ContainsSpecialLinear
import Proofs.PolynomialRings.MatrixLinearNs610ArtinGaloisNs220

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.ArtinGaloisNs1842

noncomputable section

theorem core_arithmetic_le_lem_770 {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem artin_galois_le_lem_3340 {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem artin_galois_le_lem_2962 {V A c : ℝ} (hV : 2 ≤ V) (h_step_hyp_1986 : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := artin_galois_le_lem_3340 hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (core_arithmetic_le_lem_770 hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with h_eq_hyp_4996
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h_step_hyp_13094 : (2048 : ℝ) ≤ V ^ 11 := by
    have := core_arithmetic_le_lem_770 hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [h_eq_hyp_4996, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul h_step_hyp_1986 hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have witt_subspace_eq_lem_2272 : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have witt_subspace_eq_lem_3180 : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h_step_hyp_13094 (by positivity)
  nlinarith

theorem artin_galois_le_lem_2350 {V A : ℝ} (hV : 2 ≤ V) (h_step_hyp_1986 : A ≤ V) (B : ℕ) :
    PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110
  exact artin_galois_le_lem_2962 hV h_step_hyp_1986 (by norm_num) 6 B (by norm_num)

theorem artin_galois_le_lem_578 {V A : ℝ} (hV : 2 ≤ V) (h_step_hyp_1986 : A ≤ V) (B : ℕ) :
    PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110
  exact artin_galois_le_lem_2962 hV h_step_hyp_1986 (by norm_num) 9 B (by norm_num)

theorem artin_galois_le_lem_1978 {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B m := by
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem artin_galois_le_lem_80 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_step_hyp_1986 : A ≤ V) (B : ℕ) :
    PolynomialRingsNs360.G.ArtinGaloisNs3124.coreArithmeticDef_42 A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2))) := by
  have hV1 := artin_galois_le_lem_3340 hV
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.coreArithmeticDef_42
  have hk := artin_galois_le_lem_2350 hV h_step_hyp_1986 B
  have core_arithmetic_exists_lem_758 : 0 ≤ PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 := by linarith [artin_galois_le_lem_1978 hA1 B 6]
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ V ^ 3 := by
    have := core_arithmetic_le_lem_770 hV 3
    norm_num at this
    linarith
  have hc : AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 ≤ V ^ 14400 := by
    unfold AbelianHeightsNs446.abelianHeightsDef_78
    have h_step_hyp_48100 : (10 : ℝ) ≤ V ^ 4 := by
      have := core_arithmetic_le_lem_770 hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) h_step_hyp_48100 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have h_le_hyp_7768 : (360 : ℝ) ≤ V ^ 9 := by
    have := core_arithmetic_le_lem_770 hV 9
    norm_num at this
    linarith
  have hkp : PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) := by
    calc PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) :=
          pow_le_pow_left₀ core_arithmetic_exists_lem_758 hk _
      _ = _ := by rw [← pow_mul]
  have core_arithmetic_prop_lem_2620 : 360 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2))]
    exact mul_le_mul h_le_hyp_7768 hkp (pow_nonneg core_arithmetic_exists_lem_758 _) (pow_nonneg (by linarith) _)
  have h_le_hyp_178 : (360 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2))) := by
    calc (360 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg core_arithmetic_exists_lem_758 _)) core_arithmetic_prop_lem_2620 _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2))), pow_add V 3 14400]
  have h_le_hyp_2824 : 0 ≤ AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 := sq_nonneg _
  have t1 : 6 * AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul core_arithmetic_eq_lem_23628 hc h_le_hyp_2824 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 h_le_hyp_178 (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg core_arithmetic_exists_lem_758 _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem artin_galois_le_lem_678 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_step_hyp_1986 : A ≤ V) (B : ℕ) :
    PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred4 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486)) := by
  have hV1 := artin_galois_le_lem_3340 hV
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred4
  have hk := artin_galois_le_lem_578 hV h_step_hyp_1986 B
  have schemes_curves_mem_lem_272 := artin_galois_le_lem_1978 hA1 B 72
  have hkp : PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ V ^ ((12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486) := by
    calc PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ (V ^ (12 + 9 * (B + 4))) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have h_le_hyp_10168 : 1 ≤ PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := one_le_pow₀ schemes_curves_mem_lem_272
  have h_step_hyp_48100 : (1024 : ℝ) ≤ V ^ 10 := by
    have := core_arithmetic_le_lem_770 hV 10
    norm_num at this
    linarith
  have core_arithmetic_prop_lem_2620 : 576 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486)]
    have : 576 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 15 ≤
        1024 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := by linarith
    refine this.trans ?_
    exact mul_le_mul h_step_hyp_48100 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * PolynomialRingsNs360.G.ArtinGaloisNs3124.IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) core_arithmetic_prop_lem_2620 _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem artin_galois_le_lem_2344 (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) +
      2 * PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B ≤ MatrixLinearNs610.ackermannBound B := by
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound MatrixLinearNs610.ackermannBound AbelianHeightsNs446.linear_recurrence_eq_lem_486
  norm_num
  nlinarith

theorem artin_galois_le_lem_2118 (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * AbelianHeightsNs446.linear_recurrence_eq_lem_486) + PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B ≤ MatrixLinearNs610.ackermannBound B := by
  unfold PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound MatrixLinearNs610.ackermannBound AbelianHeightsNs446.linear_recurrence_eq_lem_486
  norm_num
  nlinarith

theorem artin_galois_le_lem_722 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    PolynomialRingsNs360.G.PolynomialRingsNs1846 A B d ≤ (2 * A * m) ^ MatrixLinearNs610.ackermannBound B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have h_le_hyp_10594 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with h_mem_hyp_744
  have hV : 2 ≤ V := by nlinarith
  have hV1 := artin_galois_le_lem_3340 hV
  have h_step_hyp_1986 : A ≤ V := by nlinarith
  have h_supp_subset_hyp_12 : (m : ℝ) ≤ V := by nlinarith
  have h1 := PolynomialRingsNs360.G.ArtinGaloisNs3124.core_arithmetic_le_lem_1814 A (by linarith) B d hd
  have h2 := artin_galois_le_lem_80 hV hA1 h_step_hyp_1986 B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B ≤ V ^ (2 * PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B) := by
    calc (d : ℝ) ^ PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B ≤ (V ^ 2) ^ PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (artin_galois_le_lem_2344 B)

theorem artin_galois_le_lem_2458 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    PolynomialRingsNs360.G.PolynomialRingsNs1210 A B d 15 ≤ (2 * A * m) ^ MatrixLinearNs610.ackermannBound B := by
  have h_le_hyp_10594 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with h_mem_hyp_744
  have hV : 2 ≤ V := by nlinarith
  have hV1 := artin_galois_le_lem_3340 hV
  have h_step_hyp_1986 : A ≤ V := by nlinarith
  have h_supp_subset_hyp_12 : (m : ℝ) ≤ V := by nlinarith
  have h1 := PolynomialRingsNs360.G.ArtinGaloisNs3124.core_arithmetic_le_lem_2180 A (by linarith) B d hd 15 (by norm_num)
  have h2 := artin_galois_le_lem_678 hV hA1 h_step_hyp_1986 B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) h_supp_subset_hyp_12
  have h3 : (d : ℝ) ^ PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B ≤ V ^ PolynomialRingsNs360.G.ArtinGaloisNs3124.ackermannBound B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (artin_galois_le_lem_2118 B)

end

end MatrixLinearNs610.ArtinGaloisNs1842

namespace MatrixLinearNs610.ArtinGaloisNs1842

open PolynomialRingsNs360

noncomputable section

theorem finrank_abs_le_lem_16 (hW : MatrixLinearNs610.CoreArithmeticNs2152) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B)
    (artinGaloisDef_144 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ artinGaloisDef_144) (h_lt_hyp_930 : ℂ) (b c : ℤ) (h_le_hyp_8702 : h_lt_hyp_930 ∈ MatrixLinearNs4)
    (hq : h_lt_hyp_930 ^ 2 + (b : ℂ) * h_lt_hyp_930 + (c : ℂ) = 0) (hj0 : artinGaloisDef_834 h_lt_hyp_930 ∈ artinGaloisDef_144)
    (hsq : ∃ r ∈ artinGaloisDef_144, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ artinGaloisDef_144 : ℝ)) *
        (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 15) ^ 4 := by
  obtain ⟨r, h_mem_hyp_2328, norm_le_lem_480⟩ := hsq
  have core_arithmetic_exists_lem_828 : 1 ≤ Module.finrank ℚ artinGaloisDef_144 := Module.finrank_pos
  have h_le_hyp_13040 : (1 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) by
      have := AbelianHeightsNs446.abelian_heights_le_lem_1120 hA B (show 1 ≤ 6 * Module.finrank ℚ artinGaloisDef_144 by omega); omega))
  set K' : ℝ := (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 with hK'
  set d0 : ℝ := (Module.finrank ℚ artinGaloisDef_144 : ℝ) with h_le_hyp_10834
  have h_le_hyp_5720 : (1 : ℝ) ≤ d0 := by rw [h_le_hyp_10834]; exact_mod_cast core_arithmetic_exists_lem_828
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with IsConvexMeasureExistsPred82
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < h_lt_hyp_930.im := h_le_hyp_8702
  have h_step_hyp_11366 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_lt_hyp_930.im ^ 2 := by
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hq
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    have hb : (b : ℝ) = -2 * h_lt_hyp_930.re := by
      have e : ((b : ℝ) + 2 * h_lt_hyp_930.re) * h_lt_hyp_930.im = 0 := by linear_combination core_arithmetic_eq_of_has_deriv_lem
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_lt_hyp_930.im ^ 2 := by
      push_cast
      rw [hb] at core_arithmetic_eq_of_has_deriv_lem_2 ⊢
      linear_combination (-4) * core_arithmetic_eq_of_has_deriv_lem_2
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ h_lt_hyp_930.im
  · have diff_on_diff_exists_lem_8 := hW.1 h_lt_hyp_930 hY
    obtain ⟨d1, N, core_arithmetic_eq_lem_3242, hN1, hNX, h_step_hyp_39138, h_mem_hyp_3830⟩ :=
      PolynomialRingsNs360.G.ArtinGaloisCoreNs6.finrank_abs_le_lem_12 A B hA hU artinGaloisDef_144 hF0 h_lt_hyp_930 b c h_le_hyp_8702 hq hj0 r h_mem_hyp_2328 norm_le_lem_480
    have h_le_hyp_10206 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_le_hyp_9868 h_le_hyp_10206
    have h_subset_hyp_216 : (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast PolynomialRingsNs360.G.ArtinGaloisCoreNs6.core_arithmetic_le_lem_4996 (by linarith) B core_arithmetic_eq_lem_3242) _
    have hK0 : (0 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_mem_hyp_3830 with hc1 | norm_le_lem_26
    · have h1 : (N : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := by exact_mod_cast hc1
      have h_le_hyp_14086 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              h_step_hyp_39138
      have val_fld_588 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ val_fld_588 (by norm_num)
    · have h_log_le_hyp_632 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := PolynomialRingsNs360.G.witt_subspace_lt_lem_74 X hX1
      have h_le_hyp_7452 : 0 ≤ (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_diff_on_diff_hyp_6 : (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_le_hyp_10834]; exact_mod_cast core_arithmetic_eq_lem_3242) h_subset_hyp_216 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_log_le_hyp_632 hq4) h_le_hyp_7452
      have h_log_hyp_218 : 2 * Real.pi * h_lt_hyp_930.im - 10 ≤
          8 * ((d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans diff_on_diff_exists_lem_8 norm_le_lem_26) h2
        linarith
      have h_le_hyp_2190 : 8 * ((d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486) + 15 ≤ Z := by
        rw [IsConvexMeasureExistsPred82]
        linarith
      exact PolynomialRingsNs360.G.ArtinGaloisCoreNs6.artin_galois_le_lem_1252 X h_lt_hyp_930.im 10 _ Z 15 hy h_step_hyp_11366 hX1 h_le_hyp_7452 h_le_hyp_2190 (by norm_num)
        (by norm_num) h_log_hyp_218
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [h_step_hyp_11366]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem finrank_le_lem_64 (hW : MatrixLinearNs610.CoreArithmeticNs2152) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (abs_eq_lem_1044 : IsCM x) :
    MatrixLinearNs610.ArtinGaloisNs2718 (PolynomialRingsNs360.G.PolynomialRingsNs1210 A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ PolynomialRingsNs360.G.PolynomialRingsNs1210 A B (Module.finrank ℚ F) 15 ∧ IsPolynomialRingsExistsPred266 N x x := by
  obtain ⟨τ, a0, matrix_linear_eq_lem_4104, c0, ha0, polynomial_rings_eq_lem_1442, rfl⟩ := abs_eq_lem_1044
  obtain ⟨a, b, c, ha, hp, hq⟩ := PolynomialRingsNs360.G.ArtinGaloisCoreNs6.core_arithmetic_eq_zero_lem_120 (τ : ℂ) a0 matrix_linear_eq_lem_4104 c0 ha0 polynomial_rings_eq_lem_1442
  have hτ : (τ : ℂ) ∈ MatrixLinearNs4 := τ.im_pos
  have h_step_hyp_7800 : artinGaloisDef_834 (τ : ℂ) ∈ F := by rw [norm_iff_lem_6]; exact hx
  obtain ⟨F', h_finrank_le_hyp_92, h_step_hyp_10190, IsPolyCoeffNatDegLePred6, hj, r, h_step_hyp_29440, norm_le_lem_480⟩ :=
    PolynomialRingsNs360.G.artin_galois_eq_lem_8230 F hF τ a b c hτ ha hp hq h_step_hyp_7800
  have h_mem_hyp_1332 : (a : ℂ) * τ ∈ MatrixLinearNs4 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_step_hyp_29440, by rw [norm_le_lem_480, hD]⟩
  have supp_coeff_le_of_mvpoly_poly_lem_80 := finrank_abs_le_lem_16 hW A B hA hU F' h_step_hyp_10190 ((a : ℂ) * τ) b (a * c) h_mem_hyp_1332 hq' hj hsq
  rw [hD] at supp_coeff_le_of_mvpoly_poly_lem_80
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ PolynomialRingsNs360.G.PolynomialRingsNs1210 A B (Module.finrank ℚ F) 15 :=
    le_trans supp_coeff_le_of_mvpoly_poly_lem_80 (PolynomialRingsNs360.G.ArtinGaloisCoreNs6.core_arithmetic_le_lem_1612 (by linarith) B IsPolyCoeffNatDegLePred6 (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_7202.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := PolynomialRingsNs360.J.matrix_linear_eq_lem_7202.2.1.1 (PolynomialRingsNs360.J.matrixDef_806 a b c κ) τ τ hτ hM
  rw [PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_dvd_lem_90 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [norm_iff_lem_6] at hrel
  set g := (PolynomialRingsNs360.J.matrixDef_806 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_le_hyp_7400 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_le_hyp_7400]
  have h_eq_hyp_1618 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans h_eq_hyp_1618 hbd'

end

end MatrixLinearNs610.ArtinGaloisNs1842

namespace MatrixLinearNs610.ArtinGaloisNs1842

noncomputable section

theorem artin_galois_eq_lem_2160 {X Y : ℝ} {x : ℂ} (h : MatrixLinearNs610.ArtinGaloisNs2718 X x) (hXY : X ≤ Y) : MatrixLinearNs610.ArtinGaloisNs2718 Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField PolynomialRingsNs360 PolynomialRingsNs360.C in
theorem artin_galois_le_of_nat_deg_lem_6 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (MatrixLinearNs972 t) x)
    (hya : IsAlgebraic (MatrixLinearNs972 t) y) (hdx : (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m)
    (hdy : (minpoly (MatrixLinearNs972 t) y).natDegree ≤ m) (h_not_hyp_142 : ¬ IsCM x) (absDef_164 : IsPolynomialRingsExistsPred266 N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ MatrixLinearNs610.ackermannBound B := by
  classical
  have val_fld_3706 : MatrixLinearNs540 := artin_galois_eq_lem_3280 PolynomialRingsNs360.G.core_arithmetic_eq_lem_8568
  have val_fld_1626 : MatrixLinearNs1582 := core_arithmetic_eq_lem_9286
  have val_fld_4990 : PolynomialRingsNs1868 := core_arithmetic_eq_lem_1946
  have h_ne_zero_hyp_1506 : MatrixLinearNs1222 := polynomial_rings_eq_lem_4868
  have h_step_hyp_20296 : PolynomialRingsNs360.G.MvpolyPolyCardStruct66 := PolynomialRingsNs360.G.card_eq_lem_362
  have h_eq_hyp_3868 : PolynomialRingsNs360.J.IsMatrixLinearIffPred146 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2022
  have hfin := val_fld_3706 A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact h_not_hyp_142 (ArtinGaloisNs866.artin_galois_prop_lem_578 h_ne_zero_hyp_1506 h_step_hyp_20296 h_eq_hyp_3868 c' x hc'.1 (ArtinGaloisNs866.poly_eq_lem_198 c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd absDef_164 (polynomial_rings_eq_lem_5200 _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := val_fld_1626 N hN
  have hxy := (hΨ x y).1 absDef_164
  obtain ⟨a, x', y', h_step_hyp_25058, h_mem_hyp_1130, h_mem_hyp_934, hP⟩ := val_fld_4990 r t ht m x y hxa hya hdx hdy b hbx
  have h_step_hyp_48954 : IsPolynomialRingsExistsPred266 N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (ArtinGaloisNs866.mvpolyPolyDef_430 (Ψ j)) (by
      rw [ArtinGaloisNs866.mvpoly_poly_eq_lem_1294]
      simpa using hxy j)
    rw [ArtinGaloisNs866.mvpoly_poly_eq_lem_1294] at h1
    simpa using h1
  have h_not_hyp_106 : ¬ IsCM (x' : ℂ) := by
    intro abs_eq_lem_1044
    apply h_step_hyp_25058
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨abs_eq_lem_1044, x'.2, h_mem_hyp_1130⟩
  have hix := ArtinGaloisNs866.poly_eq_lem_198 (x' : ℂ) x'.2
  have h_lt_hyp_560 := ArtinGaloisNs866.poly_eq_lem_198 (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_hyp_560
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := PolynomialRingsNs360.G.abelian_heights_eq_lem_2758 A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_hyp_106 h_step_hyp_48954
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank h_lt_hyp_560]
    exact Nat.mul_le_mul h_mem_hyp_1130 h_mem_hyp_934
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (artin_galois_le_lem_722 hA B _ m hpos hfr)

open Polynomial IntermediateField PolynomialRingsNs360 PolynomialRingsNs360.C in
theorem sum_iff_lem (hW : MatrixLinearNs610.CoreArithmeticNs2152) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (MatrixLinearNs972 t) x).natDegree ≤ m) (abs_eq_lem_1044 : IsCM x) :
    MatrixLinearNs610.ArtinGaloisNs2718 ((2 * A * m) ^ MatrixLinearNs610.ackermannBound B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ MatrixLinearNs610.ackermannBound B ∧ IsPolynomialRingsExistsPred266 N x x := by
  obtain ⟨MatrixLinearNs996, val_fld_4070, hm0⟩ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 x).1 abs_eq_lem_1044
  have h_mem_hyp_4264 : x ∈ algebraicClosure ℚ ℂ := core_arithmetic_eq_lem_9166 MatrixLinearNs996 val_fld_4070 x hm0
  have h_diff_hyp_96 := artin_galois_eq_lem_5950 core_arithmetic_eq_lem_1946 r t ht m x h_mem_hyp_4264 hdx
  have hix := ArtinGaloisNs866.poly_eq_lem_198 x h_mem_hyp_4264
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, h_le_hyp_4398, hmN⟩ := finrank_le_lem_64 hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) abs_eq_lem_1044
  have core_arithmetic_eq_lem_3242 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := artin_galois_le_lem_2458 hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact core_arithmetic_eq_lem_3242)
    (by rw [adjoin.finrank hix]; exact h_diff_hyp_96)
  exact ⟨artin_galois_eq_lem_2160 hC hX, N, hN2, h_le_hyp_4398.trans hX, hmN⟩

end

end MatrixLinearNs610.ArtinGaloisNs1842

namespace MatrixLinearNs610

theorem artin_galois_eq_lem_522 (hW : CoreArithmeticNs2152) : ArtinGaloisNs1842 := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy h_not_hyp_142 absDef_164 =>
    MatrixLinearNs610.ArtinGaloisNs1842.artin_galois_le_of_nat_deg_lem_6 A B hA hU r t ht m x y N hxa hya hdx hdy h_not_hyp_142 absDef_164, ?_⟩
  intro x _ hdx abs_eq_lem_1044
  exact MatrixLinearNs610.ArtinGaloisNs1842.sum_iff_lem hW A B hA hU r t ht m x hdx abs_eq_lem_1044

end MatrixLinearNs610
