import Mathlib
import Proofs.ArtinGalois.GArtinGalois778

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisNs3124

noncomputable section

def IsCoreArithmeticLePred110 (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem core_arithmetic_le_lem_6634 (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ IsCoreArithmeticLePred110 A B m := by
  unfold IsCoreArithmeticLePred110
  positivity

theorem core_arithmetic_le_lem_2994 (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (AbelianHeightsNs446.MatrixLinearNs650 A B (m * d) : ℝ) ≤ IsCoreArithmeticLePred110 A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_hyp_15138 : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold AbelianHeightsNs446.MatrixLinearNs650 IsCoreArithmeticLePred110
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def ackermannBound (B : ℕ) : ℕ := (B + 4) * (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) * 360

def coreArithmeticDef_42 (A : ℝ) (B : ℕ) : ℝ := 6 * AbelianHeightsNs446.abelianHeightsDef_78 ^ 2 * (360 * IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ 360

def IsCoreArithmeticLePred4 (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * IsCoreArithmeticLePred110 A B 72 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C) ^ 4

theorem core_arithmetic_le_lem_1872 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * IsCoreArithmeticLePred110 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := core_arithmetic_le_lem_2994 A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_916 := core_arithmetic_le_lem_6634 A hA B 6
  have s1 : (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2) ≤
      IsCoreArithmeticLePred110 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2) ≤ (IsCoreArithmeticLePred110 A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * IsCoreArithmeticLePred110 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (IsCoreArithmeticLePred110 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have core_arithmetic_eq_lem_23628 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * IsCoreArithmeticLePred110 A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 core_arithmetic_eq_lem_23628
    _ = _ := (mul_assoc _ _ _).symm

theorem core_arithmetic_le_lem_1814 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    PolynomialRingsNs1846 A B d ≤ coreArithmeticDef_42 A B * (d : ℝ) ^ ackermannBound B := by
  unfold PolynomialRingsNs1846 coreArithmeticDef_42 ackermannBound
  have e : (2 * AbelianHeightsNs446.abelianHeightsDef_546) = ((360 : ℕ) : ℝ) := by norm_num [AbelianHeightsNs446.abelianHeightsDef_546]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact core_arithmetic_le_lem_1872 A hA B d hd AbelianHeightsNs446.linear_recurrence_eq_lem_486 AbelianHeightsNs446.abelianHeightsDef_78

theorem core_arithmetic_le_lem_3128 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * IsCoreArithmeticLePred110 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := core_arithmetic_le_lem_2994 A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_916 := core_arithmetic_le_lem_6634 A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have h_eq_hyp_7458 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k ≤
      IsCoreArithmeticLePred110 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k ≤ (IsCoreArithmeticLePred110 A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ IsCoreArithmeticLePred110 A B 72 ^ k := pow_nonneg h_le_hyp_916 _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k + C ≤
      (576 * IsCoreArithmeticLePred110 A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (IsCoreArithmeticLePred110 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC h_eq_hyp_7458
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * IsCoreArithmeticLePred110 A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * IsCoreArithmeticLePred110 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem core_arithmetic_le_lem_2180 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    PolynomialRingsNs1210 A B d C ≤ IsCoreArithmeticLePred4 A B C * (d : ℝ) ^ ackermannBound B := by
  unfold PolynomialRingsNs1210 IsCoreArithmeticLePred4 ackermannBound
  exact core_arithmetic_le_lem_3128 A hA B d hd C hC AbelianHeightsNs446.linear_recurrence_eq_lem_486

theorem core_arithmetic_le_lem_5324 (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ coreArithmeticDef_42 A B := by
  unfold coreArithmeticDef_42
  have := core_arithmetic_le_lem_6634 A hA B 6
  have : 0 ≤ 360 * IsCoreArithmeticLePred110 A B 6 ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) := by positivity
  positivity

theorem core_arithmetic_le_lem_6586 (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ IsCoreArithmeticLePred4 A B C := by
  unfold IsCoreArithmeticLePred4
  positivity

theorem core_arithmetic_eq_lem_19076 : PolynomialRingsNs360.G.IsArtinGaloisEqPred718 := by
  intro val_fld_4290 val_fld_2790
  obtain ⟨C, val_fld_5594, hC⟩ := val_fld_2790
  intro B
  have core_arithmetic_exists_lem_758 : 0 < ackermannBound B := by
    unfold ackermannBound
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(ackermannBound B : ℝ), by exact_mod_cast core_arithmetic_exists_lem_758, fun A hA hU => ?_⟩
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  have h1 := core_arithmetic_le_lem_5324 A h_ne_zero_hyp_1368 B
  have h2 := core_arithmetic_le_lem_6586 A B C
  refine ⟨1 + coreArithmeticDef_42 A B + IsCoreArithmeticLePred4 A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_eq_hyp_7178 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ ackermannBound B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy abs_eq_lem_1044 hr => ?_, fun x hx abs_eq_lem_1044 => ?_⟩
  · have := val_fld_4290 A B hA hU F hF x y N hx hy abs_eq_lem_1044 hr
    have := core_arithmetic_le_lem_1814 A h_ne_zero_hyp_1368 B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx abs_eq_lem_1044
    refine ⟨N, hN2, ?_, hr⟩
    have := core_arithmetic_le_lem_2180 A h_ne_zero_hyp_1368 B _ hd C val_fld_5594
    nlinarith

end

end PolynomialRingsNs360.G.ArtinGaloisNs3124

namespace PolynomialRingsNs360.G

theorem core_arithmetic_eq_lem_2082 : PolynomialRingsNs360.G.IsArtinGaloisEqPred718 := PolynomialRingsNs360.G.ArtinGaloisNs3124.core_arithmetic_eq_lem_19076

end PolynomialRingsNs360.G
