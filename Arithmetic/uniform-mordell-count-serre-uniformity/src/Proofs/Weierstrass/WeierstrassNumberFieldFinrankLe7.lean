import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

namespace AuxNs3019.AuxNs6114

open aux_sym_4157 Real Module

namespace AuxNs5830

private lemma aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aux_le_lem_5788 {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ aux_sym_226 D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with h_step_5469
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with h_step_4024
  have aux_sym_2439 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have aux_sym_1386 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have h_step_26907 : q ^ 60 = (p : ℝ) := by
    rw [h_step_4024, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_step_45122 : Real.log p = 60 * Real.log q := by
    rw [← h_step_26907, Real.log_pow]
    norm_num
  have h_step_7959 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_46413 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have aux_sym_5417 : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_46413
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_step_33219 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 aux_sym_1386
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ aux_sym_226 D h p := by
    unfold aux_sym_226
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : aux_sym_226 D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold aux_sym_226
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have h_step_38790 : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← h_step_26907]; ring
      _ ≤ aux_sym_226 D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have h_step_30924 : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right h_step_38790 (by positivity)
  have h_step_40234 : q ≤ B := (pow_le_pow_iff_left₀ aux_sym_2439 hB0 (by norm_num)).1 h_step_30924
  calc (p : ℝ) = q ^ 60 := h_step_26907.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ aux_sym_2439 h_step_40234 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma aux_eq_lem_13796 : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma finrank_le_of_weierstrass_number_field_lem_5 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (aux_sym_4971 W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (aux_sym_4971 W)) ^ 120 := one_le_pow₀ (by linarith [aux_le_lem_3525 (aux_sym_4971 W)])
  have h_step_24319 : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have h_step_42554 : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [aux_eq_lem_13796]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact h_step_24319.trans h_step_42554
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (aux_sym_4971 W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma finrank_le_of_weierstrass_number_field_lem_2 (hM : weierstrassIntermediateFieldNumberFieldDef_6) (hE : intermediateFieldNumberFieldMatrixDef_8) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W) (hp : p.Prime)
    (h_step_34892 : ¬ weierstrassMatrixZmodDef_4 W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (aux_sym_4971 W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, aux_sym_8921, h_step_43670, h_step_23599, hmul, h_step_41736, h_step_43967⟩ := hM F W p hΔ aux_sym_7610 h5 h_step_34892
    have hs := hE p L j Λ A h_step_23599 hmul h_step_41736 h_step_43967
    rw [h_step_43670] at hs
    rw [aux_eq_lem_13796]
    exact aux_le_lem_5788 hp.one_lt.le Module.finrank_pos aux_sym_8921 (aux_le_lem_3525 _) hs
  · exact finrank_le_of_weierstrass_number_field_lem_5 W (by omega)

end AuxNs5830

open AuxNs5830 in
theorem aux_lem_26542 : AuxNs5830 := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ aux_sym_7610 hp h_step_34892 => finrank_le_of_weierstrass_number_field_lem_2 hM hE W hΔ aux_sym_7610 hp h_step_34892, ?_⟩
  intro F _ _ W p hΔ aux_sym_7610 hp hns
  by_cases h5 : 5 ≤ p
  · exact finrank_le_of_weierstrass_number_field_lem_2 hM hE W hΔ aux_sym_7610 hp (hN F W p hp h5 hns)
  · exact finrank_le_of_weierstrass_number_field_lem_5 W (by omega)

end AuxNs3019.AuxNs6114
