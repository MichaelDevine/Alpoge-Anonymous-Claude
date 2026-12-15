module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart27

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

section

omit [CoreArithmeticNs3666 X]

private theorem core_arithmetic_eq_lem_19628 (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (convex_measure_mem_lem_296 x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem core_arithmetic_eq_lem_15582 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := tendsto_le_lem_12 (mid a b) (mid d c) (mid a c); have := tendsto_le_lem_12 a b (mid a c)
  have := tendsto_le_lem_12 d c (mid a c); have := tendsto_le_lem_12 a c a; have := tendsto_le_lem_12 a c c
  have := tendsto_le_lem_12 a c b; have := tendsto_le_lem_12 a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem core_arithmetic_le_lem_332 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := core_arithmetic_eq_lem_15582 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [convex_measure_le_lem_252 b a, convex_measure_le_lem_252 c d]; exact h₀
  have supp_coeff_le_of_mvpoly_poly_lem_80 : mid b d = mid (mid b a) (mid c d) :=
    core_arithmetic_eq_lem_15582 (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [convex_measure_le_lem_252 b a, convex_measure_le_lem_252 c d, ← hac] at supp_coeff_le_of_mvpoly_poly_lem_80
  have h := tendsto_le_lem_12 a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, core_arithmetic_eq_lem_19628, h₀, ← hac,
    core_arithmetic_eq_lem_19628, ← supp_coeff_le_of_mvpoly_poly_lem_80, core_arithmetic_eq_lem_19628] at h
  nlinarith

end

theorem core_arithmetic_eq_lem_9892 {V u u' : X} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := convex_measure_eq_lem_7224 u V (mid u u') V; have hr := convex_measure_eq_lem_7224 (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (convex_measure_eq_lem_4812 (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [core_arithmetic_mem_lem_1168 h] <;>
    linarith [core_arithmetic_eq_lem_19628 u u', convex_measure_le_lem_252 u' u ▸ core_arithmetic_eq_lem_19628 u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem core_arithmetic_le_lem_5946 (x y x' y' : X) :
    tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 x y' + (tensorLiouvilleDef_126 y x' + tensorLiouvilleDef_126 y y') ≤ tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [convex_measure_le_lem_3684 (x ⊞₂ y) x' y', convex_measure_le_lem_3684 x' x y, convex_measure_le_lem_3684 y' x y, convex_measure_eq_lem_500 x x', convex_measure_eq_lem_500 y x',
    convex_measure_eq_lem_500 (x ⊞₂ y) x', convex_measure_eq_lem_500 x y', convex_measure_eq_lem_500 y y', convex_measure_eq_lem_500 (x ⊞₂ y) y']

section Prod

variable {𝒦 h_step_hyp_57072 : Set X} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (h_step_hyp_16438 : ConvexMeasureConeNs22 h_step_hyp_57072) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_hyp_57072, tensorLiouvilleDef_126 x y = 0)

include h

theorem core_arithmetic_le_lem_3554 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  linarith [convex_measure_le_lem_3988 x y, h x hx y hy]

theorem core_arithmetic_le_lem_1058 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [core_arithmetic_le_lem_5946 x y x' y', h x hx y' hy', convex_measure_eq_lem_500 y x', h x' hx' y hy,
    abs_le_lem_16 (x ⊞₂ y) (x' ⊞₂ y'), abs_le_lem_16 x x', abs_le_lem_16 y y',
    core_arithmetic_le_lem_3554 h hx hy, core_arithmetic_le_lem_3554 h hx' hy']

include h_step_hyp_16438 in
theorem core_arithmetic_eq_lem_18596 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [convex_measure_eq_lem_5090 x y, convex_measure_eq_lem_5090 x y']
  apply core_arithmetic_mem_lem_1168
  rw [h x hx _ (h_step_hyp_16438.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include h_step_hyp_13302 h_step_hyp_16438

theorem core_arithmetic_eq_lem_4306 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ h_step_hyp_57072, ∀ u ∈ 𝒦, tensorLiouvilleDef_126 v u = 0 := fun v core_arithmetic_eq_lem_15176 u hu => (convex_measure_eq_lem_500 v u).trans (h u hu v core_arithmetic_eq_lem_15176)
  have hmid : ∀ v ∈ h_step_hyp_57072, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v core_arithmetic_eq_lem_15176 =>
    core_arithmetic_eq_lem_9892 (by rw [ho v core_arithmetic_eq_lem_15176 _ (h_step_hyp_13302.box x hx x' hx'), ho v core_arithmetic_eq_lem_15176 x hx, ho v core_arithmetic_eq_lem_15176 x' hx', add_zero])
  have h_le_hyp_1738 : mid x x' ∈ 𝒦 := by rw [convex_measure_le_lem_1232]; exact h_step_hyp_13302.smul _ _ (h_step_hyp_13302.box x hx x' hx')
  have hsum :=
    core_arithmetic_le_lem_332 (by rw [hmid y hy, hmid y' hy']; exact core_arithmetic_eq_lem_18596 h_step_hyp_16438 h h_le_hyp_1738 hy hy')
    (by rw [core_arithmetic_eq_lem_18596 h_step_hyp_16438 h hx' hy' hy, dist_comm]) (core_arithmetic_eq_lem_18596 h_step_hyp_16438 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [convex_measure_eq_lem_5090 x, convex_measure_eq_lem_5090 x']; exact core_arithmetic_eq_lem_18596 h_step_hyp_13302 ho hy hx hx'] at hsum
  linarith [core_arithmetic_le_lem_1058 h hx hx' hy hy', dist_comm x' x ▸ core_arithmetic_le_lem_1058 h hx' hx hy hy']

theorem core_arithmetic_eq_lem_6496 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' := by
  simp only [tensorLiouvilleDef_126]
  linarith [core_arithmetic_eq_lem_4306 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', core_arithmetic_le_lem_3554 h hx hy,
    core_arithmetic_le_lem_3554 h hx' hy']

theorem core_arithmetic_eq_lem_22214 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [convex_measure_le_lem_3988 (x ⊞₂ y) (x' ⊞₂ y'), core_arithmetic_le_lem_3554 h hx hy,
    core_arithmetic_le_lem_3554 h hx' hy', core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', convex_measure_le_lem_3988 x x', convex_measure_le_lem_3988 y y',
    core_arithmetic_le_lem_3554 h (h_step_hyp_13302.box x hx x' hx') (h_step_hyp_16438.box y hy y' hy'),
    core_arithmetic_le_lem_5946 (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    tensorLiouvilleDef_126.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', convex_measure_eq_lem_500 y x, convex_measure_eq_lem_500 y' x, convex_measure_eq_lem_500 y x', convex_measure_eq_lem_500 y' x',
    convex_measure_eq_lem_500 x' x, convex_measure_eq_lem_500 y' y, core_arithmetic_le_lem_5946 x y x x', core_arithmetic_le_lem_5946 x y y y', core_arithmetic_le_lem_5946 x' y' x x',
    core_arithmetic_le_lem_5946 x' y' y y', convex_measure_eq_zero_lem_266 x, convex_measure_eq_zero_lem_266 y, convex_measure_eq_zero_lem_266 x', convex_measure_eq_zero_lem_266 y']

end Prod

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
