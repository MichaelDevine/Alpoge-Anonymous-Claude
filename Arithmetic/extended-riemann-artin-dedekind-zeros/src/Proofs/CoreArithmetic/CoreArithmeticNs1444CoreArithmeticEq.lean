module
public import Proofs.CoreArithmetic.CoreArithmeticNs308PolynomialRings1234

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs308.CoreArithmeticNs1444

open AnalyticZeroFree ArtinDedekindLSeries

variable {C₀ C ArtinGaloisNs2926 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : CoreArithmeticNs3364} {h ε Θ : ℝ} {n κ ArtinGaloisNs2082 N : ℕ}
  (H : CoreArithmeticNs1444 C₀ C ArtinGaloisNs2926 ϑ B K ce x sc h ε Θ n κ ArtinGaloisNs2082 N)
include H

theorem core_arithmetic_eq_lem_8526 : PolynomialRingsNs52.ConvexMeasureStruct30 (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.core_arithmetic_le_lem_3592
  have h_le_hyp_1528 := H.core_arithmetic_le_lem_5098
  have hh := H.core_arithmetic_le_lem_2842
  have hc := (core_arithmetic_le_lem_1016 C₀ K).1
  have val_fld_1694 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.prop_fld_1688
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have val_fld_6406 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, h_le_hyp_1528, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right val_fld_1694 (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ coreArithmeticDef_2514 C₀ K := pow_le_pow_right₀ h_mem_hyp_2814 (by omega)
      _ ≤ sc.ω.Λ := H.hS.prop_fld_1558

theorem core_arithmetic_le_lem_1070 {m : ℕ} (hm : m ≤ coreArithmeticDef_2514 C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.core_arithmetic_le_lem_2222 hm).trans H.prop_fld_1586

theorem combinatorics_graph_iff_lem_524 : Θ ^ K ≤ sc.T := H.core_arithmetic_le_lem_1070 (by have := (core_arithmetic_le_lem_1016 C₀ K).2; omega)

theorem core_arithmetic_le_lem_2672 : (N : ℝ) ≤ sc.T := H.prop_fld_854.trans (H.core_arithmetic_le_lem_1070 (by have := (core_arithmetic_le_lem_1016 C₀ K).2; omega))

theorem core_arithmetic_le_lem_6646 : Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.core_arithmetic_le_lem_2222
  have h0 : 0 ≤ Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.prop_fld_1586
  calc Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5) = ((Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem core_arithmetic_le_lem_4250 : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.core_arithmetic_le_lem_2222
  have h_le_hyp_2356 : 2 ≤ Θ := by linarith [H.prop_fld_558, H.prop_fld_1712]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.prop_fld_854 h_le_hyp_2356 (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + polynomialRingsDef_1234 C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.core_arithmetic_le_lem_6646

theorem core_arithmetic_le_lem_4842 : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.core_arithmetic_le_lem_3592]) _

theorem core_arithmetic_le_lem_4006 (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.core_arithmetic_le_lem_5154
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.prop_fld_1712 (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem log_le_lem_1554 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.core_arithmetic_le_lem_838
  have hh := H.core_arithmetic_le_lem_2842
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  have hk := H.complex_analytic_le_lem_62
  have hC := H.hC
  have hΘ := H.core_arithmetic_le_lem_2222
  have h3 : 0 < absDef_150 C₀ ArtinGaloisNs2926 := by unfold absDef_150; have := abs_nonneg ArtinGaloisNs2926; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le infPlaceFinPlaceDiscrDef) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (absDef_150 C₀ ArtinGaloisNs2926 * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.log_le_lem_1582.trans (mul_le_mul_of_nonneg_left H.log_le_lem_978 (mul_pos h3 H.core_arithmetic_le_lem_538).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * absDef_150 C₀ ArtinGaloisNs2926 * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) infPlaceFinPlaceDiscrDef) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (absDef_150 C₀ ArtinGaloisNs2926 * n * n)) ≤
      4 * C * absDef_150 C₀ ArtinGaloisNs2926 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (absDef_150 C₀ ArtinGaloisNs2926 * n * n))
        = C * absDef_150 C₀ ArtinGaloisNs2926 * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * absDef_150 C₀ ArtinGaloisNs2926 * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.core_arithmetic_le_lem_5218 hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have h_le_hyp_6690 : (n : ℝ) ^ polynomialRingsDef_1234 C₀ ≤ Θ ^ polynomialRingsDef_1234 C₀ :=
    pow_le_pow_left₀ (by positivity) (H.core_arithmetic_le_lem_4622.trans H.prop_fld_1712) _
  have witt_subspace_eq_lem_2272 : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + polynomialRingsDef_1234 C₀) := by
    rw [pow_add]
    exact mul_le_mul H.prop_fld_854 (H.core_arithmetic_le_lem_1230.trans h_le_hyp_6690) (by positivity) (by positivity)
  have hxK : 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9 ≤ Θ := H.hxK.trans H.prop_fld_1712
  have witt_subspace_eq_lem_3180 : Θ ^ (2 * K + 1 + polynomialRingsDef_1234 C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.core_arithmetic_le_lem_1070 (by have := (core_arithmetic_le_lem_1016 C₀ K).2; omega)
  have hT := H.core_arithmetic_le_lem_3592
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + polynomialRingsDef_1234 C₀) := by positivity
  have hQ : 0 ≤ 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have witt_subspace_le_lem_560 : 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + polynomialRingsDef_1234 C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul witt_subspace_eq_lem_2272 hxK hQ hq) infPlaceFinPlaceDiscrDef
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (witt_subspace_eq_lem_3180.trans h_step_hyp_26376) infPlaceFinPlaceDiscrDef
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans witt_subspace_le_lem_560

theorem log_le_lem_270 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.core_arithmetic_le_lem_3592
  have hh := H.core_arithmetic_le_lem_2842
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  have hc := (core_arithmetic_le_lem_1016 C₀ K).1
  have h_mem_hyp_1064 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.prop_fld_1688
  obtain ⟨s, hs0, h_le_hyp_1842⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg infPlaceFinPlaceDiscrDef _, Real.rpow_inv_natCast_pow infPlaceFinPlaceDiscrDef (by norm_num)⟩
  have h_abs_le_hyp_42 : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [h_le_hyp_1842, ← pow_mul]; exact h_mem_hyp_1064
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have val_fld_6406 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.prop_fld_1688
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans h_abs_le_hyp_42
  have diff_on_diff_exists_lem_8 : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left val_fld_6406 infPlaceFinPlaceDiscrDef
        _ = s ^ 8 := by rw [← h_le_hyp_1842]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have val_fld_2864 : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have h_dvd_hyp_98 : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.core_arithmetic_le_lem_5098
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) h_abs_le_hyp_42 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 val_fld_2864
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← h_le_hyp_1842]; ring

end ArtinDedekindLSeries.Base.CoreArithmeticNs308.CoreArithmeticNs1444
