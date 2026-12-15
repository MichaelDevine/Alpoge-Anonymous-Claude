module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureCone
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart14

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

private theorem det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem core_arithmetic_eq_lem_9892 {V u u' : X} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (convex_measure_eq_lem_4812 det_eq_lem_278 ?_ ?_).symm
  · rw [core_arithmetic_mem_lem_1168 h, ← convex_measure_mem_lem_296 u u' det_eq_lem_278]
    exact (convex_measure_eq_lem_7224 u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [core_arithmetic_mem_lem_1168 h, ← convex_measure_eq_lem_434 u u' det_eq_lem_278]
    exact (convex_measure_eq_lem_7224 (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [CoreArithmeticNs3666 X] in
theorem core_arithmetic_eq_lem_15582 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine convex_measure_eq_lem_4812 det_eq_lem_278 ?_ ?_
  · have := convex_measure_le_lem_1080 a b a c det_eq_lem_278
    rw [dist_self, dist_comm b c] at this
    change dist (polynomial_rings_eq_lem_2166 a b (1 / 2)) (polynomial_rings_eq_lem_2166 a c (1 / 2)) ≤ _
    linarith
  · have := convex_measure_le_lem_1080 a c d c det_eq_lem_278
    rw [dist_self] at this
    change dist (polynomial_rings_eq_lem_2166 a c (1 / 2)) (polynomial_rings_eq_lem_2166 d c (1 / 2)) ≤ _
    linarith

omit [CoreArithmeticNs3666 X] in
theorem core_arithmetic_le_lem_332 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := core_arithmetic_eq_lem_15582 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have IsMvpolyPolyCardExistsPred10 : mid b d = mid (mid a b) (mid d c) := by
    rw [convex_measure_le_lem_252 a b, convex_measure_le_lem_252 d c] at h₀ ⊢
    exact core_arithmetic_eq_lem_15582 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := tendsto_le_lem_12 a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact convex_measure_mem_lem_296 _ _ det_eq_lem_278
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact convex_measure_mem_lem_296 _ _ det_eq_lem_278
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← IsMvpolyPolyCardExistsPred10]; exact convex_measure_mem_lem_296 _ _ det_eq_lem_278
  rw [e₀, e₁, e₂] at cn
  linarith

theorem core_arithmetic_le_lem_5946 (x y x' y' : X) : tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 x y' + (tensorLiouvilleDef_126 y x' + tensorLiouvilleDef_126 y y') ≤ tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := convex_measure_le_lem_3684 (x' ⊞₂ y') x y
  rw [convex_measure_eq_lem_500 _ x, convex_measure_eq_lem_500 _ y, convex_measure_eq_lem_500 _ (x ⊞₂ y)] at h
  linarith [convex_measure_le_lem_3684 x x' y', convex_measure_le_lem_3684 y x' y']

section Prod
variable {𝒦 h_step_hyp_57072 : Set X} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (h_step_hyp_16438 : ConvexMeasureConeNs22 h_step_hyp_57072) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_hyp_57072, tensorLiouvilleDef_126 x y = 0)

include h in
theorem core_arithmetic_le_lem_3554 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  rw [convex_measure_le_lem_3988, h x hx y hy, mul_zero, add_zero]

include h in
theorem core_arithmetic_le_lem_1058 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := core_arithmetic_le_lem_5946 x y x' y'
  rw [h x hx y' hy', convex_measure_eq_lem_500 y x', h x' hx' y hy] at this
  rw [abs_le_lem_16, abs_le_lem_16 x, abs_le_lem_16 y, core_arithmetic_le_lem_3554 h hx hy, core_arithmetic_le_lem_3554 h hx' hy']
  linarith

include h_step_hyp_16438 h in
theorem core_arithmetic_eq_lem_18596 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [convex_measure_eq_lem_5090 x, convex_measure_eq_lem_5090 x]
  exact core_arithmetic_mem_lem_1168 (by rw [h x hx _ (h_step_hyp_16438.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include h_step_hyp_13302 h_step_hyp_16438 h
theorem core_arithmetic_eq_lem_4306 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ h_step_hyp_57072, tensorLiouvilleDef_126 z (x ⊞₂ x') = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z x' := fun z hz => by
    rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z, h _ (h_step_hyp_13302.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [convex_measure_le_lem_1232]; exact h_step_hyp_13302.smul _ _ (h_step_hyp_13302.box x hx x' hx')
  have low := core_arithmetic_le_lem_332 (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [core_arithmetic_eq_lem_9892 (add y hy), core_arithmetic_eq_lem_9892 (add y' hy'), core_arithmetic_eq_lem_18596 h_step_hyp_16438 h mem hy hy'])
    (by rw [core_arithmetic_eq_lem_18596 h_step_hyp_16438 h hx' hy' hy, dist_comm]) (core_arithmetic_eq_lem_18596 h_step_hyp_16438 h hx hy hy')
  rw [core_arithmetic_mem_lem_1168 (add y hy)] at low
  have up := core_arithmetic_le_lem_1058 h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [core_arithmetic_le_lem_1058 h hx hx' hy hy']

theorem core_arithmetic_eq_lem_6496 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' := by
  rw [tensorLiouvilleDef_126, core_arithmetic_eq_lem_4306 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', core_arithmetic_le_lem_3554 h hx hy, core_arithmetic_le_lem_3554 h hx' hy', tensorLiouvilleDef_126, tensorLiouvilleDef_126]
  ring

theorem core_arithmetic_eq_lem_22214 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := h_step_hyp_13302.box x hx x' hx'
  have h_step_hyp_19990 := h_step_hyp_16438.box y hy y' hy'
  have sq : norm_integral_eq_of_measurable_lem ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = norm_integral_eq_of_measurable_lem ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [core_arithmetic_le_lem_3554 h hxx h_step_hyp_19990, convex_measure_le_lem_3988, convex_measure_le_lem_3988 x x', convex_measure_le_lem_3988 y y', core_arithmetic_le_lem_3554 h hx hy,
      core_arithmetic_le_lem_3554 h hx' hy', core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy']
    ring
  refine (convex_measure_eq_lem_7478 ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 sq).ge ?_).symm
  rw [sq, core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hxx hx h_step_hyp_19990 hy, core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hxx hx' h_step_hyp_19990 hy', core_arithmetic_le_lem_3554 h hxx h_step_hyp_19990,
    convex_measure_le_lem_3988 x x', convex_measure_le_lem_3988 y y']
  have h₁ := convex_measure_le_lem_3684 x x x'
  have h₂ := convex_measure_le_lem_3684 x' x x'
  have h₃ := convex_measure_le_lem_3684 y y y'
  have h₄ := convex_measure_le_lem_3684 y' y y'
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [convex_measure_eq_lem_500 x x', convex_measure_eq_lem_500 y y']

end Prod

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
