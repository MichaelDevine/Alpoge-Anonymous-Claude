module
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs308

open AnalyticZeroFree ArtinDedekindLSeries

def polynomialRingsDef_1234 (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def absDef_150 (C₀ ArtinGaloisNs2926 : ℝ) : ℝ := |ArtinGaloisNs2926| + 4 * C₀ + 19

def sqrtDef (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def absDef_530 (C₀ C ϑ B : ℝ) : ℝ := 10 * (sqrtDef C₀ C + C + 1) * (|B| / ϑ + 1)

def coreArithmeticDef_2688 (C₀ C ArtinGaloisNs2926 : ℝ) : ℝ := C * absDef_150 C₀ ArtinGaloisNs2926 + 1 + sqrtDef C₀ C ^ 2

def coreArithmeticDef_2514 (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + polynomialRingsDef_1234 C₀ + 5)

def coreArithmeticDef_668 (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * absDef_530 C₀ C ϑ B ^ 2))

def IsCoreArithmeticLePred214 (C₀ C ArtinGaloisNs2926 ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (coreArithmeticDef_668 C₀ C ϑ B ^ (1 / ϑ)) (4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9)))

theorem core_arithmetic_le_lem_1016 (C₀ : ℝ) (K : ℕ) : 2500 ≤ coreArithmeticDef_2514 C₀ K ∧ 2 * K + 2 + polynomialRingsDef_1234 C₀ ≤ coreArithmeticDef_2514 C₀ K := by
  unfold coreArithmeticDef_2514 polynomialRingsDef_1234; constructor <;> omega

theorem core_arithmetic_lt_lem_586 {C₀ C ArtinGaloisNs2926 : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926 := by
  have h3 : 0 < absDef_150 C₀ ArtinGaloisNs2926 := by unfold absDef_150; have := abs_nonneg ArtinGaloisNs2926; linarith
  have := mul_pos hC h3
  unfold coreArithmeticDef_2688; nlinarith [sq_nonneg (sqrtDef C₀ C)]

structure CoreArithmeticNs1444 (C₀ C ArtinGaloisNs2926 ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : CoreArithmeticNs3364) (h ε Θ : ℝ) (n κ ArtinGaloisNs2082 N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  val_fld_2606 : 0 < ϑ
  prop_fld_558 : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  prop_fld_2238 : 2 * C ≤ n
  prop_fld_1452 : 4 * absDef_530 C₀ C ϑ B ^ 2 ≤ n
  hS : ConvexMeasureNs1532.LogStruct46 ce (coreArithmeticDef_2514 C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  prop_fld_1712 : x ≤ Θ
  prop_fld_1586 : Θ ^ coreArithmeticDef_2514 C₀ K ≤ sc.T
  log_le_fld_16 : Real.log ArtinGaloisNs2082 ≤ ArtinGaloisNs2926 * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  prop_fld_854 : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem core_arithmetic_lt_lem_560 {C₀ C ArtinGaloisNs2926 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : CoreArithmeticNs3364} {h ε Θ : ℝ} {n κ ArtinGaloisNs2082 N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (val_fld_2606 : 0 < ϑ) (hx : IsCoreArithmeticLePred214 C₀ C ArtinGaloisNs2926 ϑ B ≤ x)
    (hS : ConvexMeasureNs1532.LogStruct46 ce (coreArithmeticDef_2514 C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (prop_fld_1712 : x ≤ Θ)
    (prop_fld_1586 : Θ ^ coreArithmeticDef_2514 C₀ K ≤ sc.T) (log_le_fld_16 : Real.log ArtinGaloisNs2082 ≤ ArtinGaloisNs2926 * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (prop_fld_854 : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    CoreArithmeticNs1444 C₀ C ArtinGaloisNs2926 ϑ B K ce x sc h ε Θ n κ ArtinGaloisNs2082 N := by
  have h_eq_hyp_32 : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : coreArithmeticDef_668 C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_le_hyp_7894 : 4 * C * absDef_150 C₀ ArtinGaloisNs2926 * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_step_hyp_61668 : 0 ≤ coreArithmeticDef_668 C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have h_step_hyp_28950 : coreArithmeticDef_668 C₀ C ϑ B ≤ n := by
    have h1 : (coreArithmeticDef_668 C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg h_step_hyp_61668 _) hx3 val_fld_2606.le
    rw [← Real.rpow_mul h_step_hyp_61668, one_div, inv_mul_cancel₀ val_fld_2606.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have val_fld_5610 : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg val_fld_5610 _) hx2 (by norm_num)
    rwa [← Real.rpow_mul val_fld_5610, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, val_fld_2606, h_eq_hyp_32, hxC, h_le_hyp_7894, le_trans (le_max_left _ _) h_step_hyp_28950,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_hyp_28950,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_step_hyp_28950, hS, hε, hκ, hxn, hnx, prop_fld_1712, prop_fld_1586,
    log_le_fld_16, hN1, hN2, prop_fld_854⟩

namespace CoreArithmeticNs1444

variable {C₀ C ArtinGaloisNs2926 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : CoreArithmeticNs3364} {h ε Θ : ℝ} {n κ ArtinGaloisNs2082 N : ℕ}
  (H : CoreArithmeticNs1444 C₀ C ArtinGaloisNs2926 ϑ B K ce x sc h ε Θ n κ ArtinGaloisNs2082 N)
include H

theorem core_arithmetic_le_lem_5154 : 1 ≤ x := le_trans (by norm_num) H.prop_fld_558

theorem core_arithmetic_le_lem_2542 : x ≤ sc.T :=
  (le_self_pow₀ H.core_arithmetic_le_lem_5154 (by have := (core_arithmetic_le_lem_1016 C₀ K).1; omega)).trans H.hS.artin_galois_le_lem_1846

theorem core_arithmetic_le_lem_5098 : 10 ^ 9 ≤ sc.T := H.prop_fld_558.trans H.core_arithmetic_le_lem_2542

theorem core_arithmetic_le_lem_3592 : 1 ≤ sc.T := le_trans (by norm_num) H.core_arithmetic_le_lem_5098

theorem core_arithmetic_le_lem_2222 : 1 ≤ Θ := H.core_arithmetic_le_lem_5154.trans H.prop_fld_1712

theorem core_arithmetic_le_lem_2842 : 1 ≤ h := (one_le_pow₀ H.core_arithmetic_le_lem_3592).trans H.hS.prop_fld_1688

theorem core_arithmetic_le_lem_538 : (0 : ℝ) < n := by linarith [H.hn3]

theorem core_arithmetic_le_lem_838 : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem core_arithmetic_le_lem_4622 : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.core_arithmetic_le_lem_5154 (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem log_exp_le_lem_164 : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem log_le_lem_978 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.core_arithmetic_le_lem_538]

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_56 : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem convex_measure_le_lem_1566 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg (by linarith [H.core_arithmetic_le_lem_3592]) _

theorem log_abs_le_lem_178 : ConvexMeasureNs1482.tendstoDef sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.core_arithmetic_le_lem_3592 (by norm_num)

theorem log_abs_le_lem_82 : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.core_arithmetic_le_lem_3592
  have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | coeff_ne_zero_of_val_lem
    · have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact coeff_ne_zero_of_val_lem
  obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.core_arithmetic_le_lem_2842 hT
  have h2 : Real.log ((h * sc.T) ^ coreArithmeticDef_2514 C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.convex_measure_le_lem_1784.trans h_le_hyp_11400)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.core_arithmetic_le_lem_2842)
  have hc : (1 : ℝ) ≤ coreArithmeticDef_2514 C₀ K := by
    have := (core_arithmetic_le_lem_1016 C₀ K).1
    exact_mod_cast (show 1 ≤ coreArithmeticDef_2514 C₀ K by omega)
  have h_eq_hyp_9622 : Real.log (h * sc.T) ≤ coreArithmeticDef_2514 C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg h_mem_hyp_2814) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.log_le_fld_68]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.core_arithmetic_le_lem_5154
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.core_arithmetic_le_lem_5154]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.core_arithmetic_le_lem_5154])] at this
  have core_arithmetic_eq_lem_23628 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have val_fld_2606 := H.val_fld_2606
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) val_fld_2606.le)
  linarith

theorem core_arithmetic_le_lem_2 : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.core_arithmetic_le_lem_538 _

theorem schemes_curves_le_lem_222 : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.core_arithmetic_le_lem_838 (by linarith [H.hC₀])

theorem core_arithmetic_le_lem_6612 : 1 ≤ ε⁻¹ := (one_le_inv₀ H.core_arithmetic_le_lem_2).mpr H.schemes_curves_le_lem_222

theorem core_arithmetic_le_lem_1088 : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.core_arithmetic_le_lem_538 _

theorem sum_le_lem_790 : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.core_arithmetic_le_lem_838 (by linarith [H.hC₀])

theorem core_arithmetic_le_lem_296 : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.core_arithmetic_le_lem_538.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.core_arithmetic_le_lem_838 (Nat.le_ceil C₀)

theorem artin_galois_prop_of_inf_place_lem : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.core_arithmetic_le_lem_538
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem log_le_lem_970 : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.core_arithmetic_le_lem_538]; ring

theorem core_arithmetic_le_lem_1232 : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem complex_analytic_le_lem_62 : (1 : ℝ) ≤ κ := (one_le_pow₀ H.core_arithmetic_le_lem_6612).trans H.core_arithmetic_le_lem_1232

theorem core_arithmetic_le_lem_5218 : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.core_arithmetic_le_lem_6612; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.core_arithmetic_le_lem_6612
  linarith

theorem core_arithmetic_le_lem_1230 : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ polynomialRingsDef_1234 C₀ := by
  have hr := H.core_arithmetic_le_lem_1088
  have core_arithmetic_le_lem_1142 : (n : ℝ) ≠ 0 := H.core_arithmetic_le_lem_538.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.artin_galois_prop_of_inf_place_lem, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.core_arithmetic_le_lem_296
    _ = (n : ℝ) ^ polynomialRingsDef_1234 C₀ := by rw [polynomialRingsDef_1234, ← pow_mul]; ring

theorem log_le_lem_850 : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have schemes_curves_mem_lem_272 := H.complex_analytic_le_lem_62
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.core_arithmetic_le_lem_2.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.core_arithmetic_le_lem_538) (mul_le_mul_of_nonneg_right H.core_arithmetic_le_lem_5218 H.core_arithmetic_le_lem_538.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.core_arithmetic_le_lem_538.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.log_le_lem_970] at h1
  nlinarith

theorem log_le_lem_1582 : Real.log ArtinGaloisNs2082 + n + Real.log ((κ : ℝ) * n) ≤ absDef_150 C₀ ArtinGaloisNs2926 * n * Real.log n := by
  have h1 := H.log_le_lem_850
  have hl := H.log_exp_le_lem_164
  have hn := H.core_arithmetic_le_lem_838
  have log_le_fld_16 : Real.log ArtinGaloisNs2082 ≤ |ArtinGaloisNs2926| * n * Real.log n :=
    H.log_le_fld_16.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self ArtinGaloisNs2926) H.core_arithmetic_le_lem_538.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : absDef_150 C₀ ArtinGaloisNs2926 * n * Real.log n =
      |ArtinGaloisNs2926| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold absDef_150; ring
  rw [e]; linarith

end CoreArithmeticNs1444

end ArtinDedekindLSeries.Base.CoreArithmeticNs308
