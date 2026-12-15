module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

namespace CoreArithmeticNs2544

theorem tendsto_le_lem_52 {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have h_lt_hyp_894 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have matrix_linear_exists_lem_1318 : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have core_arithmetic_eq_lem_1284 : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have h_ne_hyp_304 : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos matrix_linear_exists_lem_1318 h_lt_hyp_894
    have hr1 : t / ρ ≤ 1 := (div_le_one h_lt_hyp_894).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have linear_recurrence_eq_lem_500 : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, h_ne_hyp_304]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left linear_recurrence_eq_lem_500 matrix_linear_exists_lem_1318
    rw [div_le_iff₀ h_lt_hyp_894] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have h_le_hyp_5268 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc h_le_hyp_5268)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have h_step_hyp_52792 : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ h_le_hyp_5268] at hrx
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_52792 hr0.le, mul_pos hr0 hc]

end CoreArithmeticNs2544

namespace CoreArithmeticNs3676

variable (S : CoreArithmeticNs3676 𝔏 X)

theorem core_arithmetic_le_lem_5480 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.wittSubspaceDef_534 n z (S.R n u) ≤
      (r : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 / 2 + r * tensorLiouvilleDef_126 u z + S.defect n u z := by
  have h_step_hyp_15810 : n ∈ S.Z := S.val_fld_1920 hn
  have h_mem_hyp_2948 : S.R n u ∈ S.Z := S.prop_fld_256 n hn u hu
  have h_ne_zero_hyp_1034 : IsCardLePred12 (r • z) := core_arithmetic_le_lem_5044 hz r
  have h_step_hyp_57490 : S.R n (r • z) ∈ S.Z := S.prop_fld_256 n hn _ h_ne_zero_hyp_1034
  have h0 : IsCardLePred12 (0 : FilteredRingGrading 𝔏) := FilteredRingGrading.convex_measure_eq_zero_lem_854
  have hcmp := S.cmp n hn (S.R n u) h_mem_hyp_2948 (r • z) h_ne_zero_hyp_1034
  rw [S.prop_fld_974 n hn u hu, convex_measure_eq_lem_6884, S.convex_measure_eq_lem_1024 _ h_mem_hyp_2948 r z hz, S.convex_measure_eq_lem_1024 _ h_step_hyp_15810 r z hz] at hcmp
  have hlip := S.core_arithmetic_le_lem_1526 (S.R n u) h_mem_hyp_2948 (S.R n (r • z)) h_step_hyp_57490 u 0 hu h0
  rw [S.mvpoly_poly_eq_lem_1076 _ h_mem_hyp_2948, S.mvpoly_poly_eq_lem_1076 _ h_step_hyp_57490, sub_zero, sub_zero] at hlip
  have h_eq_hyp_7488 : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ norm_integral_eq_of_measurable_lem u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.prop_fld_608 n hn u u hu hu
  rw [convex_measure_eq_zero_lem_266] at hR
  have hmono := S.convex_measure_le_lem_300 hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have h_step_hyp_50860 : S.defect n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * tensorLiouvilleDef_126 u z := by
    unfold defect wittSubspaceDef_534
    rw [convex_measure_eq_lem_5064]
  rw [h_step_hyp_50860] at hmono
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := convex_measure_eq_zero_lem_728 u
  unfold wittSubspaceDef_534
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem u - dist (S.R n u) (S.R n (r • z)))]

theorem core_arithmetic_le_of_abs_lem_30 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    {κ e ρ : ℝ} (hκ : |tensorLiouvilleDef_126 u z| ≤ κ) (he : S.wittSubspaceDef_534 n u (S.R n z) ≤ e) (hzρ : norm_integral_eq_of_measurable_lem z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.wittSubspaceDef_534 n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.defect n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have h_le_hyp_11036 : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.core_arithmetic_le_lem_5480 hn hu hz h_le_hyp_11036
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : norm_integral_eq_of_measurable_lem z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 z) hzρ 2
  have norm_le_lem_480 : r ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.defect n u z = S.wittSubspaceDef_534 n u (S.R n z) - tensorLiouvilleDef_126 u z := rfl
  have h_le_hyp_2576 := neg_abs_le (tensorLiouvilleDef_126 u z)
  have h_le_hyp_5262 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.defect n z u = S.wittSubspaceDef_534 n z (S.R n u) - tensorLiouvilleDef_126 u z := by
    unfold defect
    rw [convex_measure_eq_lem_500]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + tensorLiouvilleDef_126 u z by linarith),
      mul_nonneg hr0.le h_le_hyp_5262]
  · rw [hD]
    nlinarith

theorem core_arithmetic_le_of_abs_lem_48 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    {κ e : ℝ} (hκ : |tensorLiouvilleDef_126 u z| ≤ κ) (he : S.wittSubspaceDef_534 n u (S.R n z) ≤ e) :
    0 ≤ S.defect n u z ∧ S.defect n u z ≤ e + κ := by
  have h0 := S.prime_le_lem_114 hn hu hz
  have h1 : S.defect n u z = S.wittSubspaceDef_534 n u (S.R n z) - tensorLiouvilleDef_126 u z := rfl
  have := neg_abs_le (tensorLiouvilleDef_126 u z)
  exact ⟨h0, by linarith⟩

theorem core_arithmetic_le_of_abs_lem_10 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    {κ e ρ : ℝ} (hκ : |tensorLiouvilleDef_126 u z| ≤ κ) (he : S.wittSubspaceDef_534 n u (S.R n z) ≤ e) (h_le_hyp_12408 : e + κ ≤ 1)
    (hzρ : norm_integral_eq_of_measurable_lem z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.defect n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.core_arithmetic_le_of_abs_lem_48 hn hu hz hκ he
  exact CoreArithmeticNs2544.tendsto_le_lem_52 hρ (h0.trans h1) h_le_hyp_12408 fun r hr0 hr1 =>
    (S.core_arithmetic_le_of_abs_lem_30 hn hu hz hκ he hzρ hr0 hr1).2

theorem core_arithmetic_le_of_abs_lem_6 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    {κ e ρ : ℝ} (hκ : |tensorLiouvilleDef_126 u z| ≤ κ) (he : S.wittSubspaceDef_534 n u (S.R n z) ≤ e) (h_le_hyp_12408 : e + κ ≤ 1)
    (hzρ : norm_integral_eq_of_measurable_lem z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.wittSubspaceDef_534 n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.core_arithmetic_le_of_abs_lem_48 hn hu hz hκ he
  have h := CoreArithmeticNs2544.tendsto_le_lem_52 hρ (h0.trans h1) h_le_hyp_12408 fun r hr0 hr1 =>
    (S.core_arithmetic_le_of_abs_lem_30 hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem core_arithmetic_le_of_abs_lem_14 {n : X} (hn : n ∈ S.ComplexAnalyticNs18) {u z : FilteredRingGrading 𝔏} (hu : IsCardLePred12 u) (hz : IsCardLePred12 z)
    (combinatoricsGraphDef_132 : IsCoreArithmeticExistsPred342 u) (hzb : IsCoreArithmeticExistsPred342 z)
    {κ e ρ : ℝ} (hκ : |tensorLiouvilleDef_126 u z| ≤ κ) (he : S.wittSubspaceDef_534 n u (S.R n z) ≤ e) (h_le_hyp_12408 : e + κ ≤ 1)
    (hzρ : norm_integral_eq_of_measurable_lem z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨prop_fld_1244, hδ⟩ := S.core_arithmetic_le_of_abs_lem_48 hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := prop_fld_1244.trans hδ
  have hA := S.core_arithmetic_le_lem_6126 hn hu hz hzb
  have hB := S.core_arithmetic_le_lem_6126 hn hz hu combinatoricsGraphDef_132
  rw [convex_measure_eq_lem_5090 z u] at hB
  have hD := S.core_arithmetic_le_of_abs_lem_10 hn hu hz hκ he h_le_hyp_12408 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have norm_le_lem_540 : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have h_lt_hyp_894 : 0 ≤ ρ := by linarith
  have h_lt_hyp_108 : √ρ ^ 2 = ρ := Real.sq_sqrt h_lt_hyp_894
  have h_le_hyp_14134 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have h_step_hyp_57098 : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr h_le_hyp_12408
  have h_le_hyp_7788 : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have val_fld_2864 : 0 ≤ 2 * √ρ * q := by positivity
  have val_fld_6406 : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, h_lt_hyp_108, norm_le_lem_540]
  have h_le_hyp_10892 : 0 ≤ ρ * √(e + κ) := mul_nonneg h_lt_hyp_894 h_le_hyp_7788
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg val_fld_2864 two_ne_zero).mp ?_
    rw [val_fld_6406]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg val_fld_2864 two_ne_zero).mp ?_
    rw [val_fld_6406]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg h_le_hyp_14134 polynomial_rings_eq_lem_1442]

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748

