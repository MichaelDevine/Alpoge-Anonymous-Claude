module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_mem_lem {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_le_lem {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_mem_lem anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne measurable_exp_eq_of_cont_lem_2.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_le_of_integrable_lem_6 {deg : L → ℝ} {x : FilteredRingGrading L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_30 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integralDef_30]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem ConvexMeasureNs78.integral_le_lem_36 {x : FilteredRingGrading L} {R : ℝ} (hR : ConvexMeasureNs78 x R) (h_le_hyp_12806 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_eq_lem_136 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_integral_eq_lem_8 {ι : Type*} {l : Filter ι} {x : FilteredRingGrading L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_le_lem_36 R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section h_step_hyp_35464
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (core_arithmetic_eq_lem_15176 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_eq_lem_496 (S : L) {y : FilteredRingGrading L} (hy : (range y.step).Finite) :
    Tendsto (fun i => tensorLiouvilleDef_126 (propIndicator (f i S)) (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y) - tensorLiouvilleDef_126 (propIndicator S) y) l (𝓝 0) := by
  refine (tendsto_integral_eq_lem_8 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [convex_measure_eq_lem_2476 (f i) (core_arithmetic_eq_lem_15176 i), CoreArithmeticExtendNs4.val_bot]
  · simp [ht, core_arithmetic_eq_lem_15176]
  · rw [integral_le_lem_134, integral_le_lem_134, ← integral_sub (integrable_le_lem_4 _ _)
      (integrable_le_lem_4 _ _)]
    simp only [convex_measure_eq_lem_466, core_arithmetic_eq_lem_15176, sub_sub_sub_cancel_right]

private theorem tendsto_eq_lem_530 {x y : FilteredRingGrading L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => tensorLiouvilleDef_126 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) x) (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y) - tensorLiouvilleDef_126 x y) l (𝓝 0) := by
  refine (tendsto_integral_eq_lem_8 hx (fun i S => tensorLiouvilleDef_126 (propIndicator (f i S)) (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y) - tensorLiouvilleDef_126 (propIndicator S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_eq_lem_496 f core_arithmetic_eq_lem_15176 ht lim S hy).congr fun i => ?_
  · simp [convex_measure_eq_lem_2476 (f i) (core_arithmetic_eq_lem_15176 i), convex_measure_eq_zero_lem_478]
  · simp [ht, convex_measure_eq_lem_2104, convex_measure_eq_lem_2214]
  · rw [integrable_integral_le_lem_6, integrable_integral_le_lem_6, ← integral_sub (integrable_le_lem_10 _ _) (integrable_le_lem_10 _ _)]
    simp only [convex_measure_eq_lem_466, convex_measure_eq_lem_2214, sub_sub_sub_cancel_right]

theorem tendsto_eq_lem_168 (x y : FilteredRingGrading L) :
    Tendsto (fun i => tensorLiouvilleDef_126 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) x) (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y)) l (𝓝 (tensorLiouvilleDef_126 x y)) := by
  have witt_subspace_eq_of_matrix_zmod_lem : ∀ i z, norm_integral_eq_of_measurable_lem (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z) = norm_integral_eq_of_measurable_lem z := fun i z => (convex_measure_le_lem_168 _ _ _ z z).2
  have short : ∀ i z z', dist (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z) (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (convex_measure_eq_lem_5148 (f i) (core_arithmetic_eq_lem_15176 i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, derivDef_58⟩ := convex_measure_exists_lem_16 x (ε := ε / 5 / (norm_integral_eq_of_measurable_lem y + 1)) (by have := convex_measure_eq_zero_lem_728 y; positivity)
  obtain ⟨y', -, hy', -, matrix_exists_lem_224⟩ := convex_measure_exists_lem_16 y (ε := ε / 5 / (norm_integral_eq_of_measurable_lem x' + 1)) (by have := convex_measure_eq_zero_lem_728 x'; positivity)
  rw [lt_div_iff₀ (by have := convex_measure_eq_zero_lem_728 y; positivity)] at derivDef_58
  rw [lt_div_iff₀ (by have := convex_measure_eq_zero_lem_728 x'; positivity)] at matrix_exists_lem_224
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_eq_lem_530 f core_arithmetic_eq_lem_15176 ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := abs_le_lem_896 y x x'
  have h₂ := abs_le_lem_896 x' y y'
  have h₃ := (abs_le_lem_896 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (convex_measure_eq_zero_lem_728 _))
  have h₄ := (abs_le_lem_896 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (convex_measure_eq_zero_lem_728 _))
  rw [witt_subspace_eq_of_matrix_zmod_lem] at h₃ h₄
  rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at h₁
  rw [convex_measure_eq_lem_500 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y), convex_measure_eq_lem_500 (convex_measure_prop_lem_10 (f i) (core_arithmetic_eq_lem_15176 i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end h_step_hyp_35464

end FilteredRingGrading
end PlacedTensorLiouville
