module
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs2200
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem convex_measure_le_of_exp_lem_10 {ce c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} (hS : ArtinDedekindLSeries.ConvexMeasureNs1532.LogStruct46 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (core_arithmetic_exists_lem_758 : Real.exp (-(k₀ * η)) ≤ sc.T) (schemes_curves_mem_lem_272 : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (h_le_hyp_7728 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    ArtinGaloisNs1314 c' sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁) sc.T ∧
      ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have h_mem_hyp_2814 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_hyp_2814 val_fld_5822
  have hp := Real.exp_pos (k₀ * η)
  have h_exp_hyp_108 : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans schemes_curves_mem_lem_272) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 val_fld_2864.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left val_fld_2864.le h_mem_hyp_2814) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have h_le_hyp_10894 : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at core_arithmetic_exists_lem_758
      have := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_758 hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have h_ne_zero_hyp_1696 : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ h_ne_zero_hyp_1696 h_exp_hyp_108 c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact h_le_hyp_7728
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
        _ ≤ h := hS.prop_fld_1688
        _ ≤ _ := h_le_hyp_10894
    exact le_of_mul_le_mul_right e1 val_fld_2864
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.convex_measure_le_lem_1784
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.prop_fld_1558
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcc)
    gcongr
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.prop_fld_2206

theorem abelian_heights_eq_lem_2442 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_53090 : ℕ, ∀ ce : ℕ, h_step_hyp_53090 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    ArtinDedekindLSeries.ConvexMeasureNs1532.LogStruct46 ce c B x sc h → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨2 * (cF + mvpoly_poly_coeff_le_lem_92) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS h_step_hyp_56632 hη val_fld_128 hk hq₀ h_le_hyp_7478 matrix_linear_eq_lem_5150 core_arithmetic_exists_lem_758 hτ schemes_curves_mem_lem_272 hK hm hlo hU
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 c) hS.prop_fld_1688
  have h_le_hyp_8398 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have h_le_hyp_7728 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨h_le_hyp_2188, h_le_hyp_14450⟩ := convex_measure_le_of_exp_lem_10 hS hh hη val_fld_128 hk core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272 hK h_le_hyp_7728 (c' := cF) (by omega)
  obtain ⟨h_le_hyp_7960, val_fld_656⟩ := convex_measure_le_of_exp_lem_10 hS hh hη val_fld_128 hk core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272 hK h_le_hyp_7728 (c' := mvpoly_poly_coeff_le_lem_92) (by omega)
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_mem_hyp_2814 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_hyp_2814 val_fld_5822
  obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := ((sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).1).trans (sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).2
  have h_le_hyp_3136 : (h * sc.T) ^ c ≤ sc.lo := hS.convex_measure_le_lem_1784
  have h_le_hyp_11368 : 1 ≤ sc.Y := ((one_le_pow₀ h_le_hyp_4734).trans h_le_hyp_3136).trans h_le_hyp_11400
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, h_val_hyp_138, h_mem_hyp_1824, h_le_hyp_860⟩ := ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem P hP hh hη val_fld_128
  have h_step_hyp_19264 : ConvexMeasureNs1910 sc.n (P.convex_measure_eq_lem_2594 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ h_step_hyp_20778 h_le_hyp_1918 => ?_, fun q _ hqz h_mem_hyp_3974 => ?_⟩
  · have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have h_step_hyp_34450 : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos h_mem_hyp_2608 _), ← Real.exp_log h_ne_zero_hyp_604]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + mvpoly_poly_coeff_le_lem_92) + 2) h_log_height_hyp_12]
    have h_mem_hyp_3552 : ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, h_step_hyp_41102, -⟩ := h_le_hyp_2188
      have e1 : ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := h_step_hyp_41102
      nlinarith
    refine hF w sc _ h_le_hyp_2188 h_le_hyp_14450 hS.polynomial_rings_iff_lem_178 hτ (P.convex_measure_eq_lem_2594 h η) Q h_step_hyp_19264 h_mem_hyp_1824 h_val_hyp_138 ?_ (by linarith)
    calc sc.Y ^ sc.n * ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left h_mem_hyp_3552 (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := h_step_hyp_34450
  · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, h_le_hyp_7960⟩ val_fld_656 q₀ hq₀ h_le_hyp_7478 0 (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 k₀ k₁).K
      (by simp) ?_ (P.convex_measure_eq_lem_2594 h η) m hm hst h_val_hyp_138 h_mem_hyp_1824 h_le_hyp_860 q ?_ (by linarith)
    · rw [hS.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact matrix_linear_eq_lem_5150
    · have h_ne_hyp_298 : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92), ← Real.exp_log polynomial_rings_eq_lem_1442]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (mvpoly_poly_coeff_le_lem_92 : ℝ) ≤ 2 * (cF + mvpoly_poly_coeff_le_lem_92) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem log_exp_le_lem_186 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_53090 : ℕ, ∀ ce : ℕ, h_step_hyp_53090 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    ArtinDedekindLSeries.ConvexMeasureNs1532.LogStruct46 ce c B x sc h → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨h_step_hyp_53090, h1⟩ := abelian_heights_eq_lem_2442 hH
  refine ⟨h_step_hyp_53090, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS h_step_hyp_56632 hη val_fld_128 hk matrix_linear_eq_lem_5150 core_arithmetic_exists_lem_758 hτ schemes_curves_mem_lem_272 hK hm hlo hU
  have hT := sc.artin_galois_le_lem_1846
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS h_step_hyp_56632 hη val_fld_128 hk (by norm_num)
    (by push_cast; linarith) h5 core_arithmetic_exists_lem_758 hτ schemes_curves_mem_lem_272 hK hm hlo hU
  simpa using this

end ArtinDedekindLSeries.CoreArithmeticNs2200
