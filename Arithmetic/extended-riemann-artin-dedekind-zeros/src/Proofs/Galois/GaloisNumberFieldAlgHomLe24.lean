module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

theorem alg_hom_exp_le_lem_5 (β₀ A a : ℝ) (K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (AuxStruct101.sc.n : ℝ) ^ 2 * (((AuxStruct101.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log AuxStruct101.x) / 10) ≤
        1 / (3 * Real.sqrt AuxStruct101.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he aux_sym_1930 hn hK0 hK h_step_17229 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ aux_sym_1930 hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl h_step_17229 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h_step_30092 : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ h_step_30092]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro AuxStruct101 R hx
  have hx2 : 2 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have h_step_42628 := le_trans (le_max_right _ _) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have ha := R.fld_404
  have h_step_39626 : (1 : ℝ) ≤ cH := by exact_mod_cast R.fld_471
  have aux_sym_9449 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have htx : Real.log AuxStruct101.x ≤ AuxStruct101.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have h_step_5230 : 0 < AuxStruct101.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ AuxStruct101.x ^ a := Real.one_le_rpow hx1 ha
  have hη := AuxStruct101.fld_2507
  rw [Real.rpow_neg hx0.le] at hη
  have h_step_27655 : (AuxStruct101.K : ℝ) * (AuxStruct101.x ^ a)⁻¹ ≤ Real.log AuxStruct101.x := by
    rw [← AuxStruct101.aux_sym_8422]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have h_step_12115 : (AuxStruct101.K : ℝ) ≤ Real.log AuxStruct101.x * AuxStruct101.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ h_step_5230] at h_step_27655
  have hK : (((AuxStruct101.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * AuxStruct101.x * AuxStruct101.x ^ a := by
    push_cast
    have h1 : Real.log AuxStruct101.x * AuxStruct101.x ^ a ≤ AuxStruct101.x * AuxStruct101.x ^ a := mul_le_mul_of_nonneg_right htx h_step_5230.le
    have h2 : AuxStruct101.x ^ a ≤ AuxStruct101.x * AuxStruct101.x ^ a := le_mul_of_one_le_left h_step_5230.le hx1
    linarith
  have hn : (AuxStruct101.sc.n : ℝ) ≤ 2 * AuxStruct101.x := by
    rw [AuxStruct101.aux_sym_4392.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_step_54865 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
  have h_step_17229 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.prime_fld_3.one_lt.le)
  have aux_sym_8976 : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log AuxStruct101.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.fld_986
  have aux_sym_10764 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log AuxStruct101.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log h_step_54865 R.fld_2985
  have h_step_11388 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * AuxStruct101.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : AuxStruct101.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log AuxStruct101.x) / 10) * AuxStruct101.x ^ 9 ≤ 1 := by
    have h_step_256 : AuxStruct101.x ^ 9 = Real.exp (9 * Real.log AuxStruct101.x) := by
      rw [show (9 : ℝ) * Real.log AuxStruct101.x = ((9 : ℕ) : ℝ) * Real.log AuxStruct101.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [h_step_256, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) aux_sym_9449,
      mul_nonneg ha aux_sym_9449]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 h_step_42628 hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK h_step_17229 hl

end aux_sym_10207.AuxNs3196
