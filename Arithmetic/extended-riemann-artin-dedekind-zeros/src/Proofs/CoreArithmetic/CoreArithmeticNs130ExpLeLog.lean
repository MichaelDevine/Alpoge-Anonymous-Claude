module

public import Proofs.CoreArithmetic.BaseCoreArithmetic1666
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem exp_le_of_log_lem_34 {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have matrix_linear_eq_lem_6442 : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h_le_hyp_6660]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem core_arithmetic_le_lem_388 {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem log_le_lem_786 : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (val_fld_128 : η ≤ 1 / 50) (i₀ val_fld_1420 : ℕ), ConvexMeasureNs1532.LogStruct46 ce c' B x sc h → c₀ ≤ ce → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → val_fld_1420 = ⌈Real.log 2 / η⌉₊ →
    ConvexMeasureNs326 c₀ sc (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) ∧ ArtinGaloisNs1314 c sc (Base.coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) sc.T ∧
      ((Base.coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη val_fld_128 i₀ val_fld_1420 hS hce _ hΘ prop_fld_1586 h_le_hyp_4440 hi₀ h_ne_hyp_194
  obtain ⟨g, hg⟩ : ∃ g, g = Base.coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420 := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have h_step_hyp_21130 : g.K = i₀ + val_fld_1420 := by rw [hg]; rfl
  have h_mem_hyp_2110 : g.η = η := by rw [hg]; rfl
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_718 : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ h_le_hyp_10286 hn).trans prop_fld_1586
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  have h_log_hyp_370 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_le_hyp_6660).trans (by linarith)
  have h_le_hyp_3008 : 0 < η⁻¹ := inv_pos.mpr hη
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (exp_le_of_log_lem_34 hΘ (by linarith)).trans (h_le_hyp_718 (c + 1) (by omega))
  have h_log_lt_hyp_30 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := by
    rw [h_ne_hyp_194]; exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_884 hη.le)
  have h_log_le_hyp_1112 : (val_fld_1420 : ℝ) * η ≤ 1 := by
    have h1 : (val_fld_1420 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right h_log_lt_hyp_30 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have h_le_hyp_10970 : (val_fld_1420 : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_3008.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) h_le_hyp_4440 h_le_hyp_3008.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [h_step_hyp_21130]
    push_cast
    have hc := core_arithmetic_le_lem_388 (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + val_fld_1420 ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + val_fld_1420 ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := h_le_hyp_718 (c + 5) (by omega)
  have h_le_hyp_7728 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [h_step_hyp_21130, h_mem_hyp_2110]
    push_cast
    refine (exp_le_of_log_lem_34 hΘ ?_).trans (h_le_hyp_718 (c + 1) (by omega))
    nlinarith
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prop_fld_1688
    nlinarith
  have h_step_hyp_57952 : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have h_mem_hyp_3552 : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.val_fld_5168.le val_fld_2864.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ h_mem_hyp_2814 hd
  have h_mem_hyp_874 : ∀ d, d + 1 ≤ c₀ + c + 6 → ArtinGaloisNs1314 d sc g sc.T := by
    intro d hd
    unfold ArtinGaloisNs1314
    refine ⟨hK, h_le_hyp_7728, ?_, (h_mem_hyp_3552 d (by omega)).trans hS.convex_measure_le_lem_1784, (h_mem_hyp_3552 d (by omega)).trans hS.prop_fld_1558,
      hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ val_fld_5822 hd
        _ ≤ h := hS.prop_fld_1688
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, h_mem_hyp_874 c (by omega), (h_mem_hyp_3552 c (by omega)).trans hS.prop_fld_2206⟩
  unfold ConvexMeasureNs326
  refine ⟨⟨?_, ?_⟩, h_mem_hyp_874 c₀ (by omega)⟩
  · rw [hS.polynomial_rings_iff_lem_178]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.prop_fld_2040

end ArtinDedekindLSeries.CoreArithmeticNs130
