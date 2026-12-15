import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEqPart2

open scoped NNReal
open Filter Topology
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

private theorem core_arithmetic_eq_lem_3290 {L : Type*} [CoreArithmeticExtendNs4 L] (u w : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ w.matrix_linear_eq_lem_3254 =
    (u ⊞₂ w).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem core_arithmetic_le_lem_1240 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (h_le_hyp_2026 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (polynomial_rings_eq_lem_496 : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (core_arithmetic_mem_lem_832 : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have val_fld_4070 : 0 < N := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ 1 / N := by positivity
  have core_arithmetic_eq_lem_1284 : 1 / N ≤ 1 := by rw [div_le_one val_fld_4070]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have h_discr_eq_hyp_4 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have h_le_hyp_1530 : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have val_fld_5152 : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h_le_hyp_1530 h_discr_eq_hyp_4 2
  have matrix_linear_eq_lem_2406 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ polynomial_rings_eq_lem_496 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406 hs
    have h2 := mul_le_mul_of_nonneg_left hb2 matrix_linear_exists_lem_1318
    have h3 := mul_le_mul_of_nonneg_left val_fld_5152 (mul_nonneg matrix_linear_exists_lem_1318 hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem abs_le_lem_1416 (y : FilteredRingGrading 𝔏) (n n' : v.T.toConvexMeasureNs1682.X) : |v.b y n - v.b y n'| ≤
    norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n' :=
  (v.abs_eq_zero_lem_218 y y).2.2.1.cont_abs_le_lem_4 n n'

theorem core_arithmetic_le_lem_3248 (x Θ : FilteredRingGrading 𝔏) : dist (v.nu_2 (x ⊞₂ Θ)) (v.nu_2 x) ≤ norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 := by
  refine ((v.abs_eq_zero_lem_218 _ _).1).trans_eq ?_
  rw [← core_arithmetic_eq_lem_3290, dist_comm, convex_measure_le_lem_3588]

theorem core_arithmetic_le_lem_1448 (x Θ T : FilteredRingGrading 𝔏) :
    v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * (v.b Θ (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254)) ≤
      v.b T (v.nu_2 (x ⊞₂ Θ)) := by
  set r := norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 with h_step_hyp_7974
  set c := v.b Θ (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254
  have hc : 0 ≤ c := by
    have := (v.convex_measure_eq_zero_lem_526 Θ x).1
    rw [convex_measure_eq_lem_500] at this
    linarith
  have val_fld_2864 : 0 ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 := dist_nonneg
  have hsq : 0 ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) := mul_nonneg val_fld_2864 (Real.sqrt_nonneg _)
  have matrix_linear_le_lem_662 := core_arithmetic_le_lem_3248 v x Θ
  have h_eq_hyp_6712 := abs_le_lem_1416 v T (v.nu_2 (x ⊞₂ Θ)) (v.nu_2 x)
  have h_eq_hyp_182 := abs_le_lem_606 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254
  rw [← h_step_hyp_7974] at matrix_linear_le_lem_662 h_eq_hyp_182
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at matrix_linear_le_lem_662 h_eq_hyp_182
    have h0 : dist (v.nu_2 (x ⊞₂ Θ)) (v.nu_2 x) = 0 := le_antisymm matrix_linear_le_lem_662 dist_nonneg
    rw [h0, mul_zero] at h_eq_hyp_6712
    rw [mul_zero] at h_eq_hyp_182
    have := abs_le.1 h_eq_hyp_6712
    have := abs_le.1 h_eq_hyp_182
    linarith
  set K := v.b T (v.nu_2 x) - tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) - K / N ≤ v.b T (v.nu_2 (x ⊞₂ Θ)) := by
    intro N hN h_le_hyp_2026
    have val_fld_4070 : (0 : ℝ) < N := by linarith
    set p₀ := v.nu_2 x
    set p₁ := v.nu_2 (x ⊞₂ Θ)
    set matrix_linear_eq_lem_1198 := v.nu_2 (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_eq_hyp_520 : (x ⊞₂ (N : ℝ≥0) • Θ).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ (N : ℝ≥0) • Θ.matrix_linear_eq_lem_3254 := by
      rw [← core_arithmetic_eq_lem_3290, FilteredRingGrading.abs_eq_lem_792]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one val_fld_4070]; exact hN⟩
    set m := polynomial_rings_eq_lem_2166 p₀ matrix_linear_eq_lem_1198 (1 / N)
    have h_le_hyp_6678 : dist p₁ matrix_linear_eq_lem_1198 ≤ (N - 1) * r := by
      refine ((v.abs_eq_zero_lem_218 _ _).1).trans ?_
      rw [h_eq_hyp_520, ← core_arithmetic_eq_lem_3290]
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      have convex_measure_eq_lem_4730 : dist Θ.matrix_linear_eq_lem_3254 ((N : ℝ≥0) • Θ.matrix_linear_eq_lem_3254) = norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 * ((N : ℝ) - 1) := by
        have h := convex_measure_eq_lem_4008 Θ.matrix_linear_eq_lem_3254 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, convex_measure_eq_lem_4730, mul_comm]
    have h_le_hyp_13366 : tensorLiouvilleDef_126 Θ.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * r ^ 2 ≤ v.b Θ matrix_linear_eq_lem_1198 := by
      refine le_trans ?_ (v.convex_measure_eq_zero_lem_526 Θ _).1
      rw [h_eq_hyp_520]
      refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
      rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, NNReal.coe_natCast]
    have h_le_hyp_7226 : N * r ^ 2 - c ≤ r * dist p₀ matrix_linear_eq_lem_1198 := by
      have := abs_le.1 (abs_le_lem_1416 v Θ matrix_linear_eq_lem_1198 p₀)
      rw [convex_measure_eq_lem_500] at h_le_hyp_13366
      rw [dist_comm]
      linarith
    have cn := convex_measure_le_lem_3406 p₀ matrix_linear_eq_lem_1198 p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine core_arithmetic_le_lem_1240 hr hc hN h_le_hyp_2026 dist_nonneg ?_ dist_nonneg h_le_hyp_6678 h_le_hyp_7226 cn
      exact matrix_linear_le_lem_662
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have core_arithmetic_prop_lem_402 := v.abs_le_lem_368 T p₀ matrix_linear_eq_lem_1198 (1 / N) ht
    have h_le_hyp_10528 : tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 ≤ v.b T matrix_linear_eq_lem_1198 := by
      refine le_trans ?_ (v.convex_measure_eq_zero_lem_526 T _).1
      rw [h_eq_hyp_520]
      refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
      rw [convex_measure_eq_lem_5064, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_le_lem_1416 v T m p₁)
    have h_le_hyp_7224 : norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * dist m p₁ ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' val_fld_2864
    have h_step_hyp_8386 : 1 / N * (tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254) ≤ 1 / N * v.b T matrix_linear_eq_lem_1198 :=
      mul_le_mul_of_nonneg_left h_le_hyp_10528 ht.1
    have e1 : 1 / N * (tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254) =
        tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 / N + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 / N := by
      simp only [K]; ring
    rw [e1] at h_step_hyp_8386
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end Place

theorem core_arithmetic_eq_lem_4124 : CoreArithmeticNs3954 := fun A q x Θ T => core_arithmetic_le_lem_1448 (A.pl q) x Θ T

end Arithmetic2.E.PolynomialRingsNs34
