module
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

namespace CoreArithmeticNs3492

theorem core_arithmetic_le_lem_6124 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end CoreArithmeticNs3492

theorem core_arithmetic_le_lem_4942 : ∀ c' : ℕ, ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → MatrixLinearNs1402 ce c c' B x h_step_hyp_47426 Θ sc h η M →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      CoreArithmeticNs2200.ConvexMeasureNs1330 c' h_step_hyp_47426 sc h η M ∧ PolynomialRingsNs52.ConvexMeasureStruct30 (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x h_step_hyp_47426 Θ sc h η M _hx s
  have h_le_hyp_5740 : c' ≤ 1000000 * (c' + 1) := by omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_mem_hyp_3464 : (100 : ℝ) ≤ h_step_hyp_47426 := s.prop_fld_1494
  have h_eq_hyp_1070 : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_1070
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_6890 : sc.T ≤ h * sc.T := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ h_le_hyp_10286 hm).trans s.step.pow_le
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk det_ne_zero_fld =>
    CoreArithmeticNs3492.core_arithmetic_le_lem_6124 h_le_hyp_6660.le hk (deriv_coeff_nat_deg_le_lem_6 k det_ne_zero_fld)
  have h_le_hyp_4006 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 1000 (by norm_num) (by omega)
  have h_lt_hyp_1032 : 0 < η := s.val_fld_6058
  have h_le_hyp_4440 : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ h_le_hyp_6660 h_lt_hyp_1032]
    exact s.step.eta
  have h_le_hyp_264 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.prime_val_lt_lem_2.polynomial_rings_iff_lem_178]
    exact inv_anti₀ (pow_pos val_fld_2864 k) (pow_le_pow_right₀ val_fld_5822 hk)
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    refine ⟨h_le_hyp_264, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ h_step_hyp_47426 := s.coreArithmeticDef_1150
        _ ≤ Θ := s.prop_fld_430
        _ ≤ _ := h_le_hyp_4006
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg val_fld_2864.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have h_le_hyp_9464 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ h_le_hyp_4734 (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.prime_val_lt_lem_2.convex_measure_le_lem_1784
  have h_le_hyp_9384 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_le_hyp_4734 h_le_hyp_5740
  have h_step_hyp_53286 : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos val_fld_2864 c') (pow_le_pow_right₀ val_fld_5822 h_le_hyp_5740)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_le_hyp_8786 : CoreArithmeticNs2200.ConvexMeasureNs1330 c' h_step_hyp_47426 sc h η M :=
    { polynomial_rings_exists_lem_300 := h_step_hyp_56632
      tot_deg_le_lem_36 := he c' (by omega)
      prop_fld_1580 := s.prime_val_lt_lem_2.prop_fld_1580
      convex_measure_le_lem_1784 := h_le_hyp_9384.trans s.prime_val_lt_lem_2.convex_measure_le_lem_1784
      prop_fld_1558 := h_le_hyp_9384.trans s.prime_val_lt_lem_2.prop_fld_1558
      prop_fld_1294 := s.prime_val_lt_lem_2.prop_fld_1294
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.prime_val_lt_lem_2.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [h_step_hyp_53286]) (Nat.cast_nonneg _)
      artin_galois_le_lem_1012 := s.prime_val_lt_lem_2.artin_galois_le_lem_1012
      prop_fld_2206 := h_le_hyp_9384.trans s.prime_val_lt_lem_2.prop_fld_2206
      prop_fld_1010 := (pow_le_pow_left₀ (by linarith) s.prop_fld_430 c').trans (deriv_coeff_nat_deg_le_lem_6 c' h_le_hyp_5740)
      polynomial_rings_le_lem_1844 := (pow_le_pow_right₀ val_fld_5822 h_le_hyp_5740).trans h_eq_hyp_1070
      prop_fld_500 := s.step.names.trans h_le_hyp_4006
      val_fld_6058 := h_lt_hyp_1032
      prop_fld_1322 := s.prop_fld_1322
      log_le_lem_1572 := (Real.log_le_log val_fld_2864 h_le_hyp_6890).trans s.hT
      log_le_fld_64 := (le_mul_of_one_le_left (by linarith [sc.log_le_lem_1052]) hn1).trans s.coreArithmeticDef_1150
      log_le_fld_74 := s.coreArithmeticDef_1150
      prop_fld_2004 := by
        rw [Real.rpow_neg val_fld_2864.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact witt_subspace_prop_of_mvpoly_poly_lem_138 2 (by norm_num) (by omega)
        exact (inv_anti₀ h_le_hyp_6660 h2).trans h_le_hyp_4440
      prop_fld_1654 := (pow_le_pow_right₀ (val_fld_5822.trans sc.polynomial_rings_le_lem_1844) h_le_hyp_5740).trans s.prime_val_lt_lem_2.prop_fld_1084 }
  have val_fld_6406 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := val_fld_6406.trans (le_mul_of_one_le_left (by positivity) h_step_hyp_26740)
  have val_fld_1694 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_eq_hyp_1070
  have h_step_hyp_6722 : PolynomialRingsNs52.ConvexMeasureStruct30 (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { prop_fld_1016 := h_le_hyp_13692.trans hS1
      prop_fld_2148 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_le_hyp_264
      prop_fld_396 := hS1
      prop_fld_560 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right val_fld_1694 (by positivity)
      prop_fld_1112 := (one_div sc.T).le
      prop_fld_2226 := inv_le_one_of_one_le₀ val_fld_5822
      coeff_nat_deg_sum_iff_lem := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos val_fld_2864 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_26740 (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_le_hyp_4734 (by omega)
          _ ≤ sc.ω.Λ := s.prime_val_lt_lem_2.prop_fld_1558⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    CoreArithmeticNs3492.core_arithmetic_le_lem_6124 (pow_nonneg h_le_hyp_6660.le _) (by norm_num)
      (by rw [← pow_mul]; exact deriv_coeff_nat_deg_le_lem_6 _ (by omega))
  have h_step_hyp_43784 : Θ ^ c' * ConvexMeasureNs1482.tendstoDef sc 9 ≤ η := by
    calc Θ ^ c' * ConvexMeasureNs1482.tendstoDef sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [ConvexMeasureNs1482.tendstoDef, Real.rpow_neg val_fld_2864.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_le_hyp_6660 _) hA) (pow_nonneg h_le_hyp_6660.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos h_le_hyp_6660 c').ne', one_mul]
      _ ≤ η := h_le_hyp_4440
  have h_le_hyp_3244 : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact CoreArithmeticNs3492.core_arithmetic_le_lem_6124 (pow_nonneg h_le_hyp_6660.le _) (by norm_num)
      (by rw [← pow_mul]; exact deriv_coeff_nat_deg_le_lem_6 _ (by omega))
  exact ⟨h_step_hyp_56632, he c' (by omega), h_le_hyp_6890, h_le_hyp_9464, sc.combinatorics_graph_le_lem_1604, h_le_hyp_8786, h_step_hyp_6722, h_step_hyp_43784, h_le_hyp_3244,
    (pow_le_pow_right₀ val_fld_5822 h_le_hyp_5740).trans h_eq_hyp_1070⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
