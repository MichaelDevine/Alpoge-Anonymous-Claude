module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

theorem sum_mem_lem_1780 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem sum_mem_lem_438 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_mem_lem_1780, ih]
    push_cast
    ring_nf

theorem abs_sum_le_of_integrable_lem {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (IsSumZmodLePred8 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (IsSumZmodLePred8 s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_mem_lem_1780, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem ConvexMeasureNs78.mono {x : FilteredRingGrading L} {R R' : ℝ} (h : ConvexMeasureNs78 x R) (le : R ≤ R') : ConvexMeasureNs78 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem ConvexMeasureNs78.smul {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (ξ : ℝ≥0) : ConvexMeasureNs78 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => convex_measure_lt_lem_302 (by simpa using ha), fun a ha => convex_measure_le_lem_886 ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [convex_measure_eq_lem_7182 hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem ConvexMeasureNs78.convex_measure_le_lem_2782 {x : FilteredRingGrading L} {R : ℝ≥0} (h : ConvexMeasureNs78 x R) : x.convex_measure_le_lem_8 R = x := by
  ext a
  rw [convex_measure_le_lem_2954]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem ConvexMeasureNs78.abs_le_lem_2132 {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureNs78 x R) (hR : 0 ≤ R) (hm : mass_2 L ≤ 1) : norm_integral_eq_of_measurable_lem x ≤ R :=
  (sq_le_sq₀ (convex_measure_eq_zero_lem_728 x) hR).1 <| (convex_measure_le_lem_3332 (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem convex_measure_le_lem_1326 (x : FilteredRingGrading L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.convex_measure_prop_lem δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem ConvexMeasureNs78.convex_measure_prop_lem {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) : ConvexMeasureNs78 (x.convex_measure_prop_lem δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((convex_measure_le_lem_1326 x hδ a).trans (h.high a (by linarith)).le)

theorem ConvexMeasureNs78.convex_measure_finite_lem_6 {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) :
    (range (x.convex_measure_prop_lem δ 0 hδ).step).Finite := by
  have := convex_measure_finite_lem_16 x 0 hδ (R + δ).toNNReal
  rwa [((h.convex_measure_prop_lem hδ).mono (Real.le_coe_toNNReal _)).convex_measure_le_lem_2782] at this

theorem ConvexMeasureNs78.sum_integral_mem_lem_12 {x : FilteredRingGrading L} {R δ : ℝ} (h : ConvexMeasureNs78 x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.convex_measure_prop_lem δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have measurableDef_6 : ∀ i : ℤ, (x.convex_measure_prop_lem δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [convex_measure_eq_lem_5548, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.convex_measure_prop_lem hδ).mono hK
  rw [sum_integral_mem_lem_2 hδ (r := K) (fun a => by rw [measurableDef_6, convex_measure_eq_lem_5548, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, measurableDef_6]

theorem ConvexMeasureNs78.abs_sum_integral_le_lem_6 {x : FilteredRingGrading L} {R φ ε δ : ℝ} (h : ConvexMeasureNs78 x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (IsSumZmodLePred8 : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * mass_2 L + 2 * K * ε) := by
  have int := integrable_eq_lem_136 fin χ h₀ h₁
  have main := abs_sum_le_of_integrable_lem hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => convex_measure_le_lem_2072 (x.anti hab)) IsSumZmodLePred8 (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [convex_measure_le_lem_156 (x.step (-(K * δ))), convex_measure_le_lem_4022 (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem sqrt_abs_le_lem_10 (hm : mass_2 L = 1) (x : FilteredRingGrading L) (c : ℝ) : dist (x.convex_measure_eq_lem_126 c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1172,
    convex_measure_eq_lem_5708, convex_measure_eq_lem_1172, convex_measure_eq_zero_lem_802, hm]
  congr 1
  ring

theorem abs_le_lem_2170 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem - y.integrable_integral_eq_of_tendsto_lem| ≤ dist x y := by
  have h := abs_le_lem_896 (const 1) x y
  have e : norm_integral_eq_of_measurable_lem (const 1 : FilteredRingGrading L) = 1 := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1096, card_sum_eq_lem_40, hm]
    simp
  rwa [convex_measure_eq_lem_1096, convex_measure_eq_lem_1096, e, one_mul, one_mul, one_mul] at h

theorem convex_measure_le_lem_4120 (hm : mass_2 L = 1) (x y : FilteredRingGrading L) : dist x.matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254 ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.matrix_linear_eq_lem_3254 (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) y.matrix_linear_eq_lem_3254
  have h₂ : dist x.matrix_linear_eq_lem_3254 (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) = dist x y := convex_measure_eq_lem_4590 x y _
  have h₃ : dist (y.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem)) y.matrix_linear_eq_lem_3254 = |y.integrable_integral_eq_of_tendsto_lem - x.integrable_integral_eq_of_tendsto_lem| := by
    rw [← sqrt_abs_le_lem_10 hm y.matrix_linear_eq_lem_3254, matrix_linear_eq_lem_3254, convex_measure_eq_lem_364]
    congr 2
    ring
  have h₄ := abs_le_lem_2170 hm y x
  rw [dist_comm] at h₄
  linarith

end FilteredRingGrading
end PlacedTensorLiouville
