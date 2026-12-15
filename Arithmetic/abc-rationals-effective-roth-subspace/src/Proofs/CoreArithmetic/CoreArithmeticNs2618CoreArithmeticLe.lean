import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.CoreArithmetic.CoreArithmeticNs178CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14

open scoped NNReal
open Filter Topology
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666 CoreArithmeticNs176 ExplicitBounds.CoreArithmeticNs178

private theorem core_arithmetic_le_lem_5966 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (h_le_hyp_2026 : c ≤ N * r ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ r) (polynomial_rings_eq_lem_496 : 0 ≤ b)
    (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcmp : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) :
    d ^ 2 ≤ 2 * c := by
  have val_fld_4070 : 0 < N := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ 1 / N := by positivity
  have hs : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one val_fld_4070]; exact hN
  have h_discr_eq_hyp_4 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have h_le_hyp_1530 : 0 ≤ N * r - c / r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have val_fld_5152 := pow_le_pow_left₀ h_le_hyp_1530 h_discr_eq_hyp_4 2
  have matrix_linear_eq_lem_2406 := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ polynomial_rings_eq_lem_496 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2
      - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
        (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406 hs
  have h2 := mul_le_mul_of_nonneg_left hb2 matrix_linear_exists_lem_1318
  have h3 := mul_le_mul_of_nonneg_left val_fld_5152 (mul_nonneg matrix_linear_exists_lem_1318 hs)
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

private theorem core_arithmetic_le_lem_2080 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) : W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N * W - B)]

section Place

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

private theorem abs_le_lem_1416 (y : FilteredRingGrading 𝔏) (n n' : v.T.toConvexMeasureNs1682.X) :
    |v.b y n - v.b y n'| ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n' :=
  (v.abs_eq_zero_lem_218 y y).2.2.1.cont_abs_le_lem_4 n n'

private theorem core_arithmetic_le_lem_3248 (x Θ : FilteredRingGrading 𝔏) : dist (v.nu_2 (x ⊞₂ Θ)) (v.nu_2 x) ≤ norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 := by
  refine (v.abs_eq_zero_lem_218 _ _).1.trans_eq ?_
  rw [← core_arithmetic_eq_lem_8996, dist_comm, convex_measure_le_lem_3588]

private theorem core_arithmetic_le_lem_1448 (x Θ T : FilteredRingGrading 𝔏) :
    v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * (v.b Θ (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254)) ≤
      v.b T (v.nu_2 (x ⊞₂ Θ)) := by
  set r := norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 with h_step_hyp_7974
  set c := v.b Θ (v.nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254
  have hc : 0 ≤ c := by
    have := (v.convex_measure_eq_zero_lem_526 Θ x).1
    rw [convex_measure_eq_lem_500] at this
    linarith
  have val_fld_2864 : 0 ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 := dist_nonneg
  have matrix_linear_le_lem_662 := core_arithmetic_le_lem_3248 v x Θ
  have h_eq_hyp_6712 := abs_le_lem_1416 v T (v.nu_2 (x ⊞₂ Θ)) (v.nu_2 x)
  have h_eq_hyp_182 := abs_le_lem_606 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254
  rw [← h_step_hyp_7974] at matrix_linear_le_lem_662 h_eq_hyp_182
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at matrix_linear_le_lem_662 h_eq_hyp_182
    rw [le_antisymm matrix_linear_le_lem_662 dist_nonneg, mul_zero] at h_eq_hyp_6712
    rw [mul_zero] at h_eq_hyp_182
    have := abs_le.1 h_eq_hyp_6712
    have := abs_le.1 h_eq_hyp_182
    have : 0 ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) := mul_nonneg val_fld_2864 (Real.sqrt_nonneg _)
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
      rw [← core_arithmetic_eq_lem_8996, FilteredRingGrading.abs_eq_lem_792]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one val_fld_4070]; exact hN⟩
    set m := polynomial_rings_eq_lem_2166 p₀ matrix_linear_eq_lem_1198 (1 / N)
    have h_le_hyp_6678 : dist p₁ matrix_linear_eq_lem_1198 ≤ (N - 1) * r := by
      refine (v.abs_eq_zero_lem_218 _ _).1.trans ?_
      rw [h_eq_hyp_520, ← core_arithmetic_eq_lem_8996]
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
    have hm : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le <|
      core_arithmetic_le_lem_5966 hr hc hN h_le_hyp_2026 dist_nonneg matrix_linear_le_lem_662 dist_nonneg h_le_hyp_6678 h_le_hyp_7226
        (convex_measure_le_lem_3406 p₀ matrix_linear_eq_lem_1198 p₁ ht)
    have core_arithmetic_prop_lem_402 := v.abs_le_lem_368 T p₀ matrix_linear_eq_lem_1198 (1 / N) ht
    have h_le_hyp_10528 : tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 ≤ v.b T matrix_linear_eq_lem_1198 := by
      refine le_trans ?_ (v.convex_measure_eq_zero_lem_526 T _).1
      rw [h_eq_hyp_520]
      refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
      rw [convex_measure_eq_lem_5064, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_le_lem_1416 v T m p₁)
    have h_le_hyp_7224 : norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * dist m p₁ ≤ norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm val_fld_2864
    have h_step_hyp_8386 := mul_le_mul_of_nonneg_left h_le_hyp_10528 ht.1
    have e1 : 1 / N * (tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 + N * tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254) =
        tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 / N + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 x.matrix_linear_eq_lem_3254 / N := by simp only [K]; ring
    rw [e1] at h_step_hyp_8386
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ ↦ v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c) - K / N)
      atTop (𝓝 (v.b T (v.nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c / r ^ 2)]) ?_
  have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h

end Place

theorem core_arithmetic_eq_lem_5300 : IsPrimeLePred80 := fun A q x Θ T ↦ core_arithmetic_le_lem_1448 (A.pl q) x Θ T

theorem core_arithmetic_lt_lem_676 : IsPrimeLePred52 := by
  intro A d q w Θ R N m IsProdLePred14 h_step_hyp_16390 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).convex_measure_eq_lem_7024 ((A.pl q).nu_2 (m • w)) = 0 :=
    ((A.pl q).abs_eq_zero_lem_218 (m • w) (m • w)).2.1
  have submodule_eq_lem_196 : ConvexMeasureNs1194 ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) :=
    convex_measure_iff_lem_166.2 (by simpa using hw.smul N)
  have mΘ : ConvexMeasureNs1194 Θ 1 ((N * R : ℕ) : ℝ) :=
    (convex_measure_iff_lem_166.2 hΘ).convex_measure_lt_lem_136 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.convex_measure_le_of_prime_lem_18 one_pos (IsProdLePred14.smul _) h_step_hyp_16390 submodule_eq_lem_196 mΘ q _ hvol
  have h1 := ((A.pl q).convex_measure_eq_zero_lem_526 ((N : ℝ≥0) • w) (m • w)).1
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_le_lem_1136 ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).nu_2 (m • w)))).2
  rw [(A.pl q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at h2
  have h3 := (A.pl q).convex_measure_eq_lem_1024 m 0 Θ ((A.pl q).nu_2 (m • w))
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h3
  have hsq := convex_measure_le_lem_3988 ((N : ℝ≥0) • w.matrix_linear_eq_lem_3254) Θ.matrix_linear_eq_lem_3254
  rw [← FilteredRingGrading.abs_eq_lem_792, core_arithmetic_eq_lem_8996, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have h_eq_hyp_2778 := core_arithmetic_le_lem_2080 (W := norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254) (B := norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254)
    (I := tensorLiouvilleDef_126 w.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254) (T := norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254) hN' hsq
  unfold primeDef_90
  rw [h3, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, convex_measure_le_lem_1476]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).nu_2 (m • w)) ≤ A.suppSumDef q ((N : ℝ≥0) • w) Θ
      + m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem ((N : ℝ≥0) • w ⊞₂ Θ).matrix_linear_eq_lem_3254 - N * m * norm_integral_eq_of_measurable_lem w.matrix_linear_eq_lem_3254 ^ 2 := by
    nlinarith
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left h_eq_hyp_2778 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) = m * m * (norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end ExplicitBounds.CoreArithmeticNs2618
