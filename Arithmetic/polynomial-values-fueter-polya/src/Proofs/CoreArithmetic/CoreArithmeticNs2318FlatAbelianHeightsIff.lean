module

public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
open CoreArithmeticNs176

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem abelian_heights_iff_lem_62 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem convex_measure_eq_lem_5090 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, convex_measure_le_lem_252]

theorem convex_measure_le_lem_3684 (z x y : X) : tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y ≤ tensorLiouvilleDef_126 z (x ⊞₂ y) := by
  have h := cont_eq_lem_76 z x y _ abelian_heights_iff_lem_62
  rw [box, convex_measure_eq_lem_5064, mid, NNReal.coe_ofNat]
  linarith

theorem convex_measure_le_lem_3988 (x y : X) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 + 2 * tensorLiouvilleDef_126 x y := by
  rw [box, convex_measure_eq_lem_6884, mul_pow, mid, core_arithmetic_eq_lem_1672 x y abelian_heights_iff_lem_62, NNReal.coe_ofNat]; ring

theorem convex_measure_eq_lem_7224 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := convex_measure_le_lem_1080 x y x' y' abelian_heights_iff_lem_62
  rw [box, box, tensor_liouville_eq_lem_858, mid, mid, NNReal.coe_ofNat]
  linarith

theorem convex_measure_eq_lem_2582 (x y : X) : tensorLiouvilleDef_126 x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  have h := abs_le_lem_16 x (polynomial_rings_eq_lem_2166 x y (1 / 2))
  rw [convex_measure_mem_lem_296 x y abelian_heights_iff_lem_62, mul_pow, abs_le_lem_16 x y, core_arithmetic_eq_lem_1672 x y abelian_heights_iff_lem_62] at h
  rw [box, convex_measure_eq_lem_5064, mid, NNReal.coe_ofNat]
  linarith

theorem convex_measure_le_lem_3588 (x y : X) : dist x (x ⊞₂ y) = norm_integral_eq_of_measurable_lem y := by
  rw [← pow_left_inj₀ dist_nonneg (convex_measure_eq_zero_lem_728 y) two_ne_zero, abs_le_lem_16, convex_measure_eq_lem_2582, convex_measure_le_lem_3988]; ring

theorem convex_measure_le_lem_486 (x x' y y' : X) : tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x' y - tensorLiouvilleDef_126 x y' + tensorLiouvilleDef_126 x' y' ≤ dist x x' * dist y y' := by
  have h := convexMeasureDef_116 x x' y y'
  simp only [abs_le_lem_16] at h
  linarith

theorem convex_measure_le_of_cont_lem_2 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (convex_measure_eq_lem_7224 _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem convex_measure_eq_lem_7478 {w x y : X} (h : norm_integral_eq_of_measurable_lem w ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ y)) (h' : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 w) h 2
  have h₂ := convex_measure_le_lem_3684 w x y
  exact convex_measure_eq_lem_4748 (by linarith)

theorem core_arithmetic_eq_lem_3116 {w x y : X} (h : norm_integral_eq_of_measurable_lem w ^ 2 ≤ norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2) (h' : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ tensorLiouvilleDef_126 w x + tensorLiouvilleDef_126 w y) :
    w = x ⊞₂ y := convex_measure_eq_lem_7478 (le_of_sq_le_sq h (convex_measure_eq_zero_lem_728 _)) h'

theorem convex_measure_eq_lem_5054 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← convex_measure_eq_lem_5964 a x y abelian_heights_iff_lem_62, ← mul_smul, ← mul_smul, mul_comm]

theorem convex_measure_mem_lem_142 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, core_arithmetic_eq_lem_12436 x (c := (a + b) / 2) abelian_heights_iff_lem_62 (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem convex_measure_eq_lem_2852 (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using convex_measure_mem_lem_142 1 0 x

theorem convex_measure_eq_lem_7098 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    polynomial_rings_eq_lem_2166 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : norm_integral_eq_of_measurable_lem ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem y ^ 2 + 2 * t * (1 - t) * tensorLiouvilleDef_126 x y := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_le_lem_1476, h₁, h₂]; ring
  refine core_arithmetic_eq_lem_3116 (by rw [hn, core_arithmetic_eq_lem_1672 x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (cont_eq_lem_76 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (cont_eq_lem_76 y x y t ht) ht.1
  rw [convex_measure_eq_zero_lem_266] at hx hy
  rw [convex_measure_eq_lem_500 y x] at hy
  rw [hn, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h₁, h₂, convex_measure_eq_lem_500 (polynomial_rings_eq_lem_2166 x y t) x, convex_measure_eq_lem_500 (polynomial_rings_eq_lem_2166 x y t) y]
  linarith

theorem abs_eq_lem_472 (V x : X) (s : ℝ≥0) : tensorLiouvilleDef_126 V (x ⊞₂ s • V) = tensorLiouvilleDef_126 V x + s * norm_integral_eq_of_measurable_lem V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', convex_measure_eq_lem_2852]
  have h := convex_measure_eq_lem_2582 (s • V) x
  rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_6884] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem core_arithmetic_eq_lem_19598 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : norm_integral_eq_of_measurable_lem (x ⊞₂ (s + r) • V) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + (s + r) ^ 2 * norm_integral_eq_of_measurable_lem V ^ 2 + 2 * (s + r) * tensorLiouvilleDef_126 V x := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x, NNReal.coe_add]; ring
  refine core_arithmetic_eq_lem_3116 (le_of_eq ?_) ?_
  · rw [hn, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ V, convex_measure_eq_lem_500 _ V,
      abs_eq_lem_472]
    ring
  · have hx := convex_measure_le_lem_3684 x (x ⊞₂ s • V) (r • V)
    rw [convex_measure_eq_lem_2582, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 x V] at hx
    rw [hn, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (_ ⊞₂ _) x, convex_measure_eq_lem_500 (_ ⊞₂ _) V, abs_eq_lem_472, abs_eq_lem_472, NNReal.coe_add]
    linarith

theorem convex_measure_eq_lem_4816 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [core_arithmetic_eq_lem_19598, dist_self, add_zero] using convex_measure_eq_lem_7224 (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem sum_le_lem_286 (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 z (x i) ≤ tensorLiouvilleDef_126 z (abs_eq_zero_lem_246 x n) := by
  induction n with
  | zero => simp [abs_eq_zero_lem_246, convex_measure_eq_zero_lem_128]
  | succ n ih =>
    rw [Finset.sum_range_succ, abs_eq_zero_lem_246]
    exact (add_le_add_left ih _).trans (convex_measure_le_lem_3684 _ _ _)

theorem sum_le_lem_972 (x : ℕ → X) (n : ℕ) : IsAbsPropPred60 x n = ((n : ℝ≥0) + 1)⁻¹ • abs_eq_zero_lem_246 x (n + 1) := by
  induction n with
  | zero => simp [IsAbsPropPred60, abs_eq_zero_lem_246, convex_measure_eq_lem_5090 (0 : X), convex_measure_eq_lem_2852]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [IsAbsPropPred60, convex_measure_eq_lem_7098 _ _ ht, ih, ← mul_smul, h₁, h₂, ← convex_measure_eq_lem_5054, abs_eq_zero_lem_246.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem core_arithmetic_eq_lem_21678 (h : CoreArithmeticNs488 K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : norm_integral_eq_of_measurable_lem (x ⊞₂ y ⊞₂ z) ^ 2 = norm_integral_eq_of_measurable_lem (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      convex_measure_eq_lem_500 z x, convex_measure_eq_lem_500 z y]
    ring
  refine core_arithmetic_eq_lem_3116 hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, convex_measure_eq_zero_lem_266]

end Flat

end PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318
