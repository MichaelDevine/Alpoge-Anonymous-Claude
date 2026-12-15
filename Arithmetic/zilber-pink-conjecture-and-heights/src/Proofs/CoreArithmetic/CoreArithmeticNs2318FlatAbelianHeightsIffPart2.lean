module

public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem abelian_heights_iff_lem_62 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

private lemma core_arithmetic_eq_lem_736 (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • polynomial_rings_eq_lem_2166 x y (1 / 2) := rfl

theorem convex_measure_eq_lem_5090 (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (convex_measure_le_lem_252 x y)

theorem convex_measure_le_lem_3684 (z x y : X) : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y ≤ tensorLiouvilleDef_126 z (x ⊞₂ y) := by
  have := cont_eq_lem_76 z x y (1 / 2) abelian_heights_iff_lem_62
  rw [core_arithmetic_eq_lem_736, convex_measure_eq_lem_5064]; push_cast; linarith

theorem convex_measure_le_lem_3988 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 + 2 * tensorLiouvilleDef_126 x y := by
  rw [core_arithmetic_eq_lem_736, convex_measure_eq_lem_6884, mul_pow, core_arithmetic_eq_lem_1672 x y abelian_heights_iff_lem_62]; push_cast; ring

theorem convex_measure_eq_lem_7224 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := convex_measure_le_lem_1080 x y x' y' abelian_heights_iff_lem_62
  rw [core_arithmetic_eq_lem_736, core_arithmetic_eq_lem_736, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]; push_cast; linarith

theorem convex_measure_eq_lem_2582 (x y : X) : tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  have e := abs_le_lem_16 x (polynomial_rings_eq_lem_2166 x y (1 / 2))
  rw [convex_measure_mem_lem_296 x y abelian_heights_iff_lem_62] at e
  rw [core_arithmetic_eq_lem_736, convex_measure_eq_lem_5064]; push_cast
  linarith [core_arithmetic_eq_lem_1672 x y abelian_heights_iff_lem_62, abs_le_lem_16 x y]

theorem convex_measure_le_lem_3588 (x y : X) : dist x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem y := by
  have e := abs_le_lem_16 x (x ⊞₂ y)
  rw [convex_measure_le_lem_3988, convex_measure_eq_lem_2582] at e
  exact (sq_eq_sq₀ dist_nonneg (convex_measure_eq_zero_lem_728 y)).1 (by linarith)

theorem convex_measure_le_lem_486 (x x' y y' : X) :
    tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y - tensorLiouvilleDef_126 x y' + tensorLiouvilleDef_126 x' y' ≤ dist x x' * dist y y' := by
  linarith [CoreArithmeticNs176.convexMeasureDef_116 x x' y y', abs_le_lem_16 x y, abs_le_lem_16 x' y, abs_le_lem_16 x y',
    abs_le_lem_16 x' y']

theorem convex_measure_le_of_cont_lem_2 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [convex_measure_eq_lem_7224 p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem core_arithmetic_eq_lem_3116 {w x y : X} (h : norm_integral_eq_of_measurable_lem w ^ 2 ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2)
    (h' : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y) :
    w = x ⊞₂ y :=
  convex_measure_eq_lem_4748 (by linarith [convex_measure_le_lem_3684 w x y])

theorem convex_measure_eq_lem_7478 {w x y : X} (h : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ y))
    (h' : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y) : w = x ⊞₂ y :=
  core_arithmetic_eq_lem_3116 (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 w) h 2) h'

theorem convex_measure_eq_lem_5054 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [core_arithmetic_eq_lem_736, core_arithmetic_eq_lem_736, ← CoreArithmeticNs2318.convex_measure_eq_lem_5964 a x y abelian_heights_iff_lem_62, smul_smul, smul_smul, mul_comm]

theorem convex_measure_mem_lem_142 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := core_arithmetic_eq_lem_12436 x (a := a) (b := b) (c := (a + b) / 2) abelian_heights_iff_lem_62 (by push_cast; ring)
  rw [core_arithmetic_eq_lem_736, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem convex_measure_eq_lem_2852 (x : X) : x ⊞₂ 0 = x := by
  have := convex_measure_mem_lem_142 (1 : ℝ≥0) 0 x
  rwa [one_smul, CoreArithmeticNs3666.zero_smul', add_zero, one_smul] at this

theorem convex_measure_eq_lem_7098 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    polynomial_rings_eq_lem_2166 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := convex_measure_le_lem_3684 x (a • x) (b • y)
  have hy := convex_measure_le_lem_3684 y (a • x) (b • y)
  have hp := convex_measure_le_lem_3988 (a • x) (b • y)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, ha, hb] at hx
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 y x, ha, hb] at hy
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, ha, hb] at hp
  apply convex_measure_eq_lem_4748
  rw [core_arithmetic_eq_lem_1672 x y ht, hp, convex_measure_eq_lem_500 (polynomial_rings_eq_lem_2166 x y t)]
  have hg := cont_eq_lem_76 (a • x ⊞₂ b • y) x y t ht
  rw [convex_measure_eq_lem_500 _ x, convex_measure_eq_lem_500 _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem abs_eq_lem_472 (V x : X) (s : ℝ≥0) : tensorLiouvilleDef_126 V (x ⊞₂ s • V) = tensorLiouvilleDef_126 V x + s * norm_integral_eq_of_measurable_lem V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [CoreArithmeticNs3666.zero_smul', convex_measure_eq_lem_2852]
  have h := convex_measure_eq_lem_2582 (s • V) x
  rw [convex_measure_eq_lem_5090 (s • V) x, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_6884] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem core_arithmetic_eq_lem_19598 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := convex_measure_le_lem_3684 x (x ⊞₂ s • V) (r • V)
  rw [convex_measure_eq_lem_2582, convex_measure_eq_lem_500 x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply core_arithmetic_eq_lem_3116 <;>
    simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ V, abs_eq_lem_472] at h ⊢ <;>
    push_cast <;> linarith

theorem convex_measure_eq_lem_4816 (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← core_arithmetic_eq_lem_19598, ← core_arithmetic_eq_lem_19598]
  simpa using convex_measure_eq_lem_7224 (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem sum_le_lem_286 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 z (x i) ≤ tensorLiouvilleDef_126 z (abs_eq_zero_lem_246 x n) := by
  induction n with
  | zero => simp [CoreArithmeticNs3666.abs_eq_zero_lem_246, convex_measure_eq_zero_lem_128]
  | succ n ih =>
    rw [Finset.sum_range_succ, CoreArithmeticNs3666.abs_eq_zero_lem_246]
    linarith [convex_measure_le_lem_3684 z (abs_eq_zero_lem_246 x n) (x n)]

theorem sum_le_lem_972 (x : ℕ → X) (n : ℕ) :
    IsAbsPropPred60 x n = ((n : ℝ≥0) + 1)⁻¹ • abs_eq_zero_lem_246 x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [CoreArithmeticNs176.IsAbsPropPred60, ih, convex_measure_eq_lem_7098 _ _ hτ, smul_smul, e1, e2, ← convex_measure_eq_lem_5054]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem core_arithmetic_eq_lem_21678 (h : CoreArithmeticNs488 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, tensorLiouvilleDef_126 c (x ⊞₂ y ⊞₂ z) = tensorLiouvilleDef_126 c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [convex_measure_eq_zero_lem_266] at h1
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500] at h2
  exact convex_measure_eq_lem_4748 (by linarith)

end Flat

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
