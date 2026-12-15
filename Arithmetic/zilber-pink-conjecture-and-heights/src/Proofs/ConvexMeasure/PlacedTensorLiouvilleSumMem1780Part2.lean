module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

theorem sum_mem_lem_1780 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem sum_mem_lem_438 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_mem_lem_1780, ih]; push_cast; ring_nf

theorem abs_sum_le_of_integrable_lem {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (IsSumZmodLePred8 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, sum_mem_lem_1780,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (IsSumZmodLePred8 t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_2520 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem convex_measure_le_lem_1710 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem ConvexMeasureNs78.mono {x : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureNs78 x R) (le : R ≤ R') : ConvexMeasureNs78 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem ConvexMeasureNs78.smul {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (ξ : ℝ≥0) : ConvexMeasureNs78 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [convex_measure_ne_zero_lem_168] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [convex_measure_eq_lem_7182 hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem ConvexMeasureNs78.convex_measure_le_lem_2782 {x : FilteredRingGrading L} {R : ℝ≥0} (h : ConvexMeasureNs78 x R) : x.convex_measure_le_lem_8 R = x := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_le_lem_2954]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem ConvexMeasureNs78.abs_le_lem_2132 {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (hR : 0 ≤ R) (hm : mass_2 L ≤ 1) :
    norm_integral_eq_of_measurable_lem x ≤ R := by
  nlinarith [convex_measure_eq_zero_lem_728 x, convex_measure_le_lem_3332 (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem convex_measure_le_lem_1326 (x : FilteredRingGrading L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.convex_measure_prop_lem δ 0 hδ).step a ≤ x.step a := by
  rw [convex_measure_eq_lem_5548, zero_add, sub_zero]
  exact x.anti (convex_measure_le_lem_2520 hδ a)

theorem ConvexMeasureNs78.convex_measure_prop_lem {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) :
    ConvexMeasureNs78 (x.convex_measure_prop_lem δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [convex_measure_eq_lem_5548, zero_add, sub_zero]
  · exact h.low _ (by linarith [convex_measure_le_lem_1710 hδ a])
  · exact h.high _ (by linarith [convex_measure_le_lem_2520 hδ a])

theorem ConvexMeasureNs78.convex_measure_finite_lem_6 {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) :
    (range (x.convex_measure_prop_lem δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [convex_measure_eq_lem_5548, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem ConvexMeasureNs78.sum_integral_mem_lem_12 {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.convex_measure_prop_lem δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.convex_measure_prop_lem hδ
  rw [sum_integral_mem_lem_2 hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [convex_measure_eq_lem_5548, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [convex_measure_eq_lem_5548, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem ConvexMeasureNs78.abs_sum_integral_le_lem_6 {x : FilteredRingGrading L} {R φ ε δ : ℝ} (h : ConvexMeasureNs78 x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (IsSumZmodLePred8 : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * mass_2 L + 2 * K * ε) := by
  have h_le_hyp_11792 : 0 ≤ (K : ℝ) * δ := by positivity
  have H := abs_sum_le_of_integrable_lem hδ hφ
    (fun a b => (integrable_eq_lem_136 fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => convex_measure_le_lem_2072 (x.anti hab)) IsSumZmodLePred8 (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold mass_2
  gcongr
  exact sub_le_self _ (convex_measure_le_lem_4022 _)

theorem sqrt_abs_le_lem_10 (hm : mass_2 L = 1) (x : FilteredRingGrading L) (c : ℝ) : dist (x.convex_measure_eq_lem_126 c) x = |c| := by
  have hsq : dist (x.convex_measure_eq_lem_126 c) x ^ 2 = c ^ 2 := by
    rw [integral_eq_lem_174, convex_measure_eq_lem_5954, convex_measure_mem_lem_276, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, convex_measure_eq_lem_3834, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_le_lem_2170 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem| ≤ dist x y := by
  have : IsProbabilityMeasure (complex_analytic_eq_lem_698 x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using measurable_eq_lem_174 x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (complex_analytic_eq_lem_698 x y) := (convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)
  have core_arithmetic_eq_lem_15176 := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (complex_analytic_eq_lem_698 x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at core_arithmetic_eq_lem_15176
  rw [← Real.sqrt_sq dist_nonneg, integral_eq_lem_174, integral_eq_lem_418 x y, integrable_integral_eq_lem_28 x y,
    ← integral_sub (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at core_arithmetic_eq_lem_15176
  linarith

theorem convex_measure_le_lem_4120 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ 2 * dist x y := by
  have e : y.matrix_linear_eq_lem_3254 = (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)).convex_measure_eq_lem_126 (x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem) := by
    rw [convex_measure_eq_lem_364, FilteredRingGrading.matrix_linear_eq_lem_3254]; ring_nf
  calc dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ dist x.matrix_linear_eq_lem_3254 (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) + dist (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) y.matrix_linear_eq_lem_3254 :=
        dist_triangle _ _ _
    _ = dist x y + |x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem| := by
        rw [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_lem_4590, e, dist_comm (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)), sqrt_abs_le_lem_10 hm]
    _ ≤ 2 * dist x y := by linarith [abs_le_lem_2170 hm x y]

end FilteredRingGrading
end PlacedTensorLiouville
