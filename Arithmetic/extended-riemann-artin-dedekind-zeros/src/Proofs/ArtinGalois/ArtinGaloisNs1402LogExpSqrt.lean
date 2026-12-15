module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

theorem log_exp_sqrt_le_lem_2 (β₀ A a : ℝ) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (ArtinGaloisNs846.sc.n : ℝ) ^ 2 * (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log ArtinGaloisNs846.x) / 10) ≤
        1 / (3 * Real.sqrt ArtinGaloisNs846.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he core_arithmetic_le_lem_1142 hn hK0 hK h_ne_zero_hyp_608 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl h_ne_zero_hyp_608 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h_lt_hyp_1232 : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ h_lt_hyp_1232]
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
  intro ArtinGaloisNs846 R hx
  have hx2 : 2 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have h_step_hyp_48178 := le_trans (le_max_right _ _) hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have h_le_hyp_11060 : (1 : ℝ) ≤ cH := by exact_mod_cast R.prop_fld_356
  have matrix_linear_exists_lem_1318 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have htx : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have h_lt_hyp_200 : 0 < ArtinGaloisNs846.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ ArtinGaloisNs846.x ^ a := Real.one_le_rpow hx1 ha
  have hη := ArtinGaloisNs846.prop_fld_2004
  rw [Real.rpow_neg hx0.le] at hη
  have h_le_hyp_7728 : (ArtinGaloisNs846.K : ℝ) * (ArtinGaloisNs846.x ^ a)⁻¹ ≤ Real.log ArtinGaloisNs846.x := by
    rw [← ArtinGaloisNs846.matrix_linear_eq_lem_10742]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have h_step_hyp_13734 : (ArtinGaloisNs846.K : ℝ) ≤ Real.log ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_200] at h_le_hyp_7728
  have hK : (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ a := by
    push_cast
    have h1 : Real.log ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ a := mul_le_mul_of_nonneg_right htx h_lt_hyp_200.le
    have h2 : ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ a := le_mul_of_one_le_left h_lt_hyp_200.le hx1
    linarith
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ 2 * ArtinGaloisNs846.x := by
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_ne_zero_hyp_608 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.prime_fld_4.one_lt.le)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.prop_fld_724
  have mvpoly_poly_ideal_exists_lem_42 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log h_norm_lt_hyp_98 R.prop_fld_2394
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * ArtinGaloisNs846.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : ArtinGaloisNs846.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log ArtinGaloisNs846.x) / 10) * ArtinGaloisNs846.x ^ 9 ≤ 1 := by
    have h_eq_hyp_32 : ArtinGaloisNs846.x ^ 9 = Real.exp (9 * Real.log ArtinGaloisNs846.x) := by
      rw [show (9 : ℝ) * Real.log ArtinGaloisNs846.x = ((9 : ℕ) : ℝ) * Real.log ArtinGaloisNs846.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [h_eq_hyp_32, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) matrix_linear_exists_lem_1318,
      mul_nonneg ha matrix_linear_exists_lem_1318]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 h_step_hyp_48178 hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK h_ne_zero_hyp_608 hl

end ArtinDedekindLSeries.ArtinGaloisNs1402
