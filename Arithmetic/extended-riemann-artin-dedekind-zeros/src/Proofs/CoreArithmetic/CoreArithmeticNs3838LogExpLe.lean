module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

open Classical

theorem log_exp_le_lem_128 (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : CoreArithmeticNs3364) (h η ε₁ : ℝ) (M : ℕ), ConvexMeasureNs1532.LogStruct46 ce c'' B x sc h → LogStruct c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc ∧ ∃ g : CoreArithmeticNs2422, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ ConvexMeasureNs326 c₀ sc g ∧ ArtinGaloisNs1314 c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' prop_fld_290 ce h_ne_zero_hyp_552 h_le_hyp_3372 B x Θ sc h η ε₁ M hS hSt hε0 prop_fld_734 h_le_hyp_13772
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) prop_fld_290
  have norm_le_lem_26 : 2500 ≤ c'' := le_trans (le_max_right _ _) prop_fld_290
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_20182 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_718 : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hSt.pow_le
  have h_le_hyp_2356 : 8 * Θ ≤ sc.T := by
    have := h_le_hyp_718 2 (by omega)
    nlinarith
  have h_le_hyp_2042 : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := h_le_hyp_718 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ val_fld_5822
  have hh : sc.T ^ c'' ≤ h := hS.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := h_step_hyp_45072.trans hh
  have h_le_hyp_2020 : (0 : ℝ) < h := by linarith
  have hη := hSt.coeff_eq_lem_930
  have h_le_hyp_3008 := hSt.eta
  have h_step_hyp_9014 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_log_lt_hyp_14 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_le_hyp_578 : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.convex_measure_le_lem_2342
    norm_num at *
    linarith
  have h_exp_le_hyp_66 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h_log_le_hyp_578
      _ = 2 := Real.exp_log (by norm_num)
  have polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := by
    unfold ConvexMeasureNs1482.IsTendstoEqPred20
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (h_le_hyp_718 _ norm_le_lem_26)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.coreArithmeticDef_1150
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := h_le_hyp_718 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg h_lt_hyp_1728.le]
        norm_cast
      rw [e1, hS.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  have h_step_hyp_48100 : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have h_lt_hyp_2054 : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have h_log_le_hyp_432 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have h_log_le_hyp_828 : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos h_lt_hyp_2054
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with artin_galois_exists_lem_838
  set val_fld_1420 := ⌈Real.log 2 / η⌉₊ with h_ne_hyp_194
  have h_le_hyp_7438 : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_432 hη.le)
  have h_log_lt_hyp_2 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_log_lt_hyp_14.le hη.le)
  have h_le_hyp_12012 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_log_le_hyp_364 : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right h_le_hyp_7438 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_log_le_hyp_1112 : (val_fld_1420 : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right h_log_lt_hyp_2 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_exp_hyp_104 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr h_log_le_hyp_364
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log h_lt_hyp_2054]
      _ ≤ Θ * 2 := mul_le_mul h_le_hyp_13772 h_exp_le_hyp_66 (Real.exp_pos _).le h_le_hyp_6660
      _ = 2 * Θ := mul_comm _ _
  have h_exp_hyp_58 : Real.exp ((val_fld_1420 : ℝ) * η) ≤ 4 := by
    calc Real.exp ((val_fld_1420 : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_log_le_hyp_1112
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have h_abs_le_hyp_20 : ((kl + val_fld_1420 : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_le_hyp_828 h_le_hyp_3008 (inv_nonneg.mpr hη.le) h_le_hyp_6660
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul h_step_hyp_9014.le h_le_hyp_3008 (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have h_le_hyp_7728 : Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((val_fld_1420 : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul h_exp_hyp_104 h_exp_hyp_58 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have h_le_hyp_5088 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_step_hyp_57952 : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right h_le_hyp_2020.le (Real.exp_le_one_iff.mpr (by linarith))
  have h_ne_zero_hyp_1696 : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos h_le_hyp_2020 (Real.exp_pos _)
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  obtain ⟨g, h_lt_hyp_672, h_mem_hyp_2110, h_step_hyp_21130⟩ : ∃ g : CoreArithmeticNs2422, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + val_fld_1420 :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + val_fld_1420, h_ne_zero_hyp_1696, hη, by linarith [hSt.convex_measure_le_lem_2342]⟩, rfl, rfl, rfl⟩
  have h_mem_hyp_3552 : g.β * sc.T ≤ h * sc.T := by
    rw [h_lt_hyp_672]
    exact mul_le_mul_of_nonneg_right h_step_hyp_57952 h_lt_hyp_1728.le
  have h_le_hyp_4640 : 0 ≤ g.β * sc.T := by
    rw [h_lt_hyp_672]
    exact mul_nonneg h_ne_zero_hyp_1696.le h_lt_hyp_1728.le
  have h_step_hyp_16678 : ∀ a : ℕ, a + 1 ≤ c'' → ArtinGaloisNs1314 a sc g sc.T := by
    intro a ha
    unfold ArtinGaloisNs1314
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩
    · rw [h_step_hyp_21130]
      exact h_abs_le_hyp_20
    · rw [h_step_hyp_21130, h_mem_hyp_2110]
      exact h_le_hyp_7728
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ val_fld_5822 ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [h_lt_hyp_672, h_le_hyp_5088]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (h_exp_hyp_104.trans (by linarith)) (pow_pos h_lt_hyp_1728 a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ h_le_hyp_4640 h_mem_hyp_3552 a).trans ((pow_le_pow_right₀ h_mem_hyp_2814 (by omega)).trans hS.convex_measure_le_lem_1784)
    · exact (pow_le_pow_left₀ h_le_hyp_4640 h_mem_hyp_3552 a).trans ((pow_le_pow_right₀ h_mem_hyp_2814 (by omega)).trans hS.prop_fld_1558)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 (by omega))
      linarith
  refine ⟨polynomial_rings_exists_lem_300, g, h_mem_hyp_2110, h_step_hyp_21130, ?_, ?_, h_step_hyp_16678 c hcc, ?_, ?_⟩
  · rw [h_lt_hyp_672]
    exact h_le_hyp_5088
  · unfold ConvexMeasureNs326
    refine ⟨⟨?_, ?_⟩, h_step_hyp_16678 c₀ hc0⟩
    · rw [hS.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 h_ne_zero_hyp_552)
    · rw [h_lt_hyp_672, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (h_exp_hyp_104.trans (by linarith)) (inv_nonneg.mpr h_le_hyp_2020.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.prop_fld_2040
  · exact (pow_le_pow_left₀ h_le_hyp_4640 h_mem_hyp_3552 c).trans ((pow_le_pow_right₀ h_mem_hyp_2814 (by omega)).trans hS.prop_fld_2206)
  · have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
    exact (pow_le_pow_right₀ val_fld_2938 (by omega)).trans hS.prop_fld_1084

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
