module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3308MatrixLinearMem

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs162

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_eq_lem_1402 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ArtinGaloisNs846.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (ArtinGaloisNs846.sc.n : ℝ) ≤ R.Z ∧ ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.sc.n ArtinGaloisNs846.q ∧
      0 ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 ∧ ArtinGaloisNs846.matrix_linear_mem_lem_514 ≤ R.β * R.Z ∧ (R.r' : ℝ) * ArtinGaloisNs846.a₀ ≤ ArtinGaloisNs846.matrix_linear_mem_lem_514 ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨polynomial_rings_eq_lem_7034, hF⟩ := hF h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨h_mem_hyp_2718, h_step_hyp_4104, hB⟩ := CoreArithmeticNs3308.matrix_linear_mem_of_mvpoly_poly_lem_134 ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max polynomial_rings_eq_lem_7034 h_mem_hyp_2718, fun ArtinGaloisNs846 R hx => ?_⟩
  have hxF : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hxB : h_mem_hyp_2718 ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_step_hyp_14174, -, -, -, -, -, hP, -⟩ := hF ArtinGaloisNs846 R hxF
  obtain ⟨h_step_hyp_6980, h_step_hyp_36302⟩ := hB ArtinGaloisNs846.x hxB
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans h_step_hyp_4104 hxB
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have h_log_hyp_534 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have hS := ArtinGaloisNs846.prime_val_lt_lem_2
  have val_fld_5822 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : (1 : ℝ) ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_3136 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822)) hS.convex_measure_le_lem_1784
  have h_le_hyp_11400 : ArtinGaloisNs846.sc.lo ≤ ArtinGaloisNs846.sc.Y := ArtinGaloisNs846.sc.combinatorics_graph_le_lem_1604
  have h_log_hyp_74 : Real.log ArtinGaloisNs846.sc.Y ≤ B * Real.log ArtinGaloisNs846.x := hS.log_le_fld_68
  have hn : ArtinGaloisNs846.sc.n = ⌈ArtinGaloisNs846.x⌉₊ := hS.n_eq
  have hnx : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_le_hyp_8546 : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
  have h_ne_zero_hyp_738 : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.prop_fld_1034
  have h_log_le_hyp_746 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_log_le_hyp_444 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) h_ne_zero_hyp_738
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have h_le_hyp_9354 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have h_log_le_hyp_688 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x := by
    have h1 := Real.log_le_log (by linarith) R.prop_fld_2394
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have h_log_le_hyp_330 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have h_eq_hyp_8088 := ArtinGaloisNs846.log_le_fld_28
  have h_step_hyp_20748 := ArtinGaloisNs846.log_eventually_lem_2
  have h_mem_hyp_2086 : (0 : ℝ) < ArtinGaloisNs846.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ArtinGaloisNs846.val_fld_724.out)
  have h_log_lt_hyp_32 : Real.log ArtinGaloisNs846.q < (R.r' + 1) * Real.log Q + ArtinGaloisNs846.sc.n * Real.log R.q₀ + 3 * Real.log ArtinGaloisNs846.sc.lo := by
    have h := Real.log_lt_log h_mem_hyp_2086 R.val_fld_1696
    have h_step_hyp_48448 : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have h_ne_zero_hyp_1386 : ((R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have h_ne_zero_hyp_706 : (ArtinGaloisNs846.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero h_step_hyp_48448 h_ne_zero_hyp_1386) h_ne_zero_hyp_706, Real.log_mul h_step_hyp_48448 h_ne_zero_hyp_1386, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_hyp_39776 : Real.log ArtinGaloisNs846.sc.lo ≤ B * Real.log ArtinGaloisNs846.x :=
    le_trans (Real.log_le_log (by linarith) h_le_hyp_11400) h_log_hyp_74
  have e1 : (ArtinGaloisNs846.sc.n : ℝ) * Real.log Q ≤ (ArtinGaloisNs846.x + 1) * Real.log K₀ :=
    mul_le_mul hnx h_log_le_hyp_444 (by linarith) (by linarith)
  have e2 : (ArtinGaloisNs846.sc.n : ℝ) * Real.log R.q₀ ≤ (ArtinGaloisNs846.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log ArtinGaloisNs846.x) :=
    mul_le_mul hnx h_log_le_hyp_688 h_log_le_hyp_330 (by linarith)
  have matrix_linear_eq_lem_9940 : Real.log K₀ ≤ (ArtinGaloisNs846.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have h_log_le_hyp_760 : (ArtinGaloisNs846.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, matrix_linear_eq_lem_9940, h_step_hyp_39776, h_step_hyp_6980, h_eq_hyp_8088, h_log_lt_hyp_32, h_log_le_hyp_444]
  have hnr : ArtinGaloisNs846.sc.n ≤ R.r' := by
    have : (ArtinGaloisNs846.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right h_log_le_hyp_760 (by linarith)
    exact_mod_cast this
  have h_lt_hyp_742 : (0 : ℝ) < Q := by linarith
  have h_le_hyp_1464 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h_le_hyp_3136)
  have h_eq_hyp_6570 : (Q : ℝ) ^ R.r' ≤ ArtinGaloisNs846.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left h_le_hyp_1464 (pow_pos h_lt_hyp_742 _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := by ring
      _ ≤ ArtinGaloisNs846.q := R.prop_fld_1184
  have h_log_le_hyp_552 : (R.r' : ℝ) * Real.log Q ≤ Real.log ArtinGaloisNs846.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos h_lt_hyp_742 _) h_eq_hyp_6570
  have h_le_hyp_4118 : (R.r' : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_le_hyp_746
    linarith
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.prop_fld_306
  have h_step_hyp_48090 : ArtinGaloisNs846.x ^ (120 : ℕ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_card_le_hyp_320 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have val_fld_588 : (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul h_card_le_hyp_320 h_step_hyp_48090 (by positivity) (by positivity)) R.card_le_fld_14
  have h_le_hyp_6380 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_step_hyp_59316 : ArtinGaloisNs846.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_6380) val_fld_588
  have h_le_hyp_12144 : (8 : ℝ) ≤ ArtinGaloisNs846.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ ArtinGaloisNs846.x) 112)
  have h_le_hyp_6580 : 8 * ArtinGaloisNs846.x ^ 8 ≤ ArtinGaloisNs846.x ^ 120 := by
    have h1 : ArtinGaloisNs846.x ^ 120 = ArtinGaloisNs846.x ^ 8 * ArtinGaloisNs846.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h_le_hyp_12144 (by positivity)
  have h_le_hyp_10028 : ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_step_hyp_60530 : 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 120 := by linarith [h_le_hyp_6580, h_le_hyp_10028, sq_nonneg ArtinGaloisNs846.x]
  have h_eq_hyp_4680 : 3 * ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have h_eq_hyp_4280 : ArtinGaloisNs846.x + 1 ≤ 2 * ArtinGaloisNs846.x ^ 2 := by linarith
  have ha₀ : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  have h_step_hyp_22374 : ArtinGaloisNs846.matrix_linear_mem_lem_514 = 2 * ArtinGaloisNs846.x ^ 2 * ArtinGaloisNs846.a₀ := rfl
  have h_lt_hyp_2140 : 0 ≤ ArtinGaloisNs846.a₀ := by rw [ha₀]; positivity
  have h_lt_hyp_1290 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_le_hyp_3932 : ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have h_le_hyp_11368 : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, ArtinGaloisNs846.sc.combinatorics_graph_le_lem_1878]
  obtain ⟨hA1, hA2⟩ := h_step_hyp_14174
  have h_lt_hyp_2062 : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.prop_fld_1988]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * ArtinGaloisNs846.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_step_hyp_60530 h_lt_hyp_1290.le) val_fld_588
  have hP1 : (1 : ℝ) ≤ Fintype.card R.ArtinGaloisNs1844 := by
    have : 0 < Fintype.card R.ArtinGaloisNs1844 := by
      have : 0 < R.poly_coeff_mem_of_mvpoly_lem := by unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem convexMeasureDef_162; omega
      have : 0 < ArtinGaloisNs846.I := R.I_pos
      simp only [ArtinGaloisNs1672.ArtinGaloisNs1844, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans h_le_hyp_4118 (le_trans h_step_hyp_60530 h_step_hyp_59316), le_trans hnx (le_trans h_eq_hyp_4280 (le_trans h_step_hyp_60530 h_step_hyp_59316)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_11368 h_le_hyp_3932) h_lt_hyp_2062) hA1) hA2,
    by rw [h_step_hyp_22374]; positivity, ?_, ?_, ?_⟩
  · rw [h_step_hyp_22374, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ h_lt_hyp_1290]
    have := mul_le_mul_of_nonneg_left hZ2 h_lt_hyp_2140
    linarith
  · rw [h_step_hyp_22374]
    exact mul_le_mul_of_nonneg_right h_le_hyp_4118 h_lt_hyp_2140
  · have h_step_hyp_56740 : ArtinGaloisNs846.x ^ (-8 : ℝ) = (ArtinGaloisNs846.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_diff_hyp : (0 : ℝ) < R.Z := by linarith [R.prop_fld_1142]
    have key : 8 * (Fintype.card R.ArtinGaloisNs1844 : ℝ) * ArtinGaloisNs846.x ^ 8 ≤ ArtinGaloisNs846.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (8 * ArtinGaloisNs846.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans h_le_hyp_6580 h_step_hyp_59316) (by positivity) h_diff_hyp.le
      have h2 : (1 : ℝ) ≤ ArtinGaloisNs846.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 h_le_hyp_6380
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [h_step_hyp_56740, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have h_lt_hyp_2178 : (0 : ℝ) < ArtinGaloisNs846.x ^ 8 := by positivity
    have lhs : 2 * (ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.ArtinGaloisNs1844 : ℝ)) =
        ArtinGaloisNs846.a₀ * (8 * Fintype.card R.ArtinGaloisNs1844) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : ArtinGaloisNs846.I * ArtinGaloisNs846.a₀ * (ArtinGaloisNs846.x ^ 8)⁻¹ = ArtinGaloisNs846.a₀ * ArtinGaloisNs846.I / ArtinGaloisNs846.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) h_lt_hyp_2178]
    have := mul_le_mul_of_nonneg_left key h_lt_hyp_2140
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs162
