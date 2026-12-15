import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

namespace Corollaries.CoreArithmeticNs3564

open AbcStatement Real Module

namespace AbelianHeightsNs500

private lemma log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma abelian_heights_le_lem_626 {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ tensorLiouvilleDef_6 D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with h_step_hyp_6264
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with h_step_hyp_4582
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have polynomial_rings_eq_lem_774 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have h_eq_hyp_4640 : q ^ 60 = (p : ℝ) := by
    rw [h_step_hyp_4582, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_log_le_hyp_966 : Real.log p = 60 * Real.log q := by
    rw [← h_eq_hyp_4640, Real.log_pow]
    norm_num
  have h_log_hyp_70 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_log_le_hyp_998 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have diff_on_diff_exists_lem_8 : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_log_le_hyp_998
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_le_hyp_9312 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 polynomial_rings_eq_lem_774
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ tensorLiouvilleDef_6 D h p := by
    unfold tensorLiouvilleDef_6
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : tensorLiouvilleDef_6 D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold tensorLiouvilleDef_6
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have h_le_hyp_10858 : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← h_eq_hyp_4640]; ring
      _ ≤ tensorLiouvilleDef_6 D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have h_le_hyp_8638 : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right h_le_hyp_10858 (by positivity)
  have h_step_hyp_45578 : q ≤ B := (pow_le_pow_iff_left₀ polynomial_rings_eq_lem_1442 hB0 (by norm_num)).1 h_le_hyp_8638
  calc (p : ℝ) = q ^ 60 := h_eq_hyp_4640.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ polynomial_rings_eq_lem_1442 h_step_hyp_45578 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma finrank_le_lem_296 : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma finrank_le_lem_270 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (jInv W)) ^ 120 := one_le_pow₀ (by linarith [log_height_le_lem_50 (jInv W)])
  have h_le_hyp_6776 : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have h_step_hyp_48100 : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [finrank_le_lem_296]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact h_le_hyp_6776.trans h_step_hyp_48100
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (jInv W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma finrank_le_of_prime_lem_2 (hM : FinrankMatrixPrimeStruct4) (hE : IsFinrankMatrixPrimeLePred2) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) (hp : p.Prime)
    (h_eq_hyp_6070 : ¬ IsMatrixZmodExistsPred4 W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (jInv W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622, h_step_hyp_26672, hmul, h_step_hyp_47216, h_step_hyp_49662⟩ := hM F W p hΔ abs_eq_lem_1044 h5 h_eq_hyp_6070
    have hs := hE p L j Λ A h_step_hyp_26672 hmul h_step_hyp_47216 h_step_hyp_49662
    rw [h_eq_hyp_7622] at hs
    rw [finrank_le_lem_296]
    exact abelian_heights_le_lem_626 hp.one_lt.le Module.finrank_pos IsPolyCoeffNatDegLePred6 (log_height_le_lem_50 _) hs
  · exact finrank_le_lem_270 W (by omega)

end AbelianHeightsNs500

open AbelianHeightsNs500 in
theorem abelian_heights_le_lem_950 : AbelianHeightsNs500 := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ abs_eq_lem_1044 hp h_eq_hyp_6070 => finrank_le_of_prime_lem_2 hM hE W hΔ abs_eq_lem_1044 hp h_eq_hyp_6070, ?_⟩
  intro F _ _ W p hΔ abs_eq_lem_1044 hp hns
  by_cases h5 : 5 ≤ p
  · exact finrank_le_of_prime_lem_2 hM hE W hΔ abs_eq_lem_1044 hp (hN F W p hp h5 hns)
  · exact finrank_le_lem_270 W (by omega)

end Corollaries.CoreArithmeticNs3564
