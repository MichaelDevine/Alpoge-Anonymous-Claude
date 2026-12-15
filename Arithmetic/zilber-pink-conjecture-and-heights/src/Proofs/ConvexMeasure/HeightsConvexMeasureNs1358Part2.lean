module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

class ConvexMeasureNs1358 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  tensorLiouvilleDef_126 : X → X → ℝ
  convex_measure_eq_lem_500 : ∀ x y, tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x
  integral_eq_lem_174 : ∀ x y, dist x y ^ 2 = tensorLiouvilleDef_126 x x + tensorLiouvilleDef_126 y y - 2 * tensorLiouvilleDef_126 x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  convex_measure_le_lem_1476 : ∀ (t : ℝ≥0) x y, tensorLiouvilleDef_126 (t • x) y = t * tensorLiouvilleDef_126 x y
  prop_fld_1086 : ∀ z x y, tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y ≤ tensorLiouvilleDef_126 z (box x y)
  convex_measure_eq_lem_5090 : ∀ x y, box x y = box y x
  convex_measure_eq_lem_2852 : ∀ x, box x 0 = x
  convex_measure_eq_lem_5054 : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  artin_galois_eq_lem_3140 : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  prop_fld_1570 : ∀ x y, tensorLiouvilleDef_126 (box x y) (box x y) = tensorLiouvilleDef_126 x x + tensorLiouvilleDef_126 y y + 2 * tensorLiouvilleDef_126 x y
  prop_fld_840 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export ConvexMeasureNs1358 (tensorLiouvilleDef_126)
infixl:65 " ⊞ " => ConvexMeasureNs1358.box

noncomputable abbrev norm_integral_eq_of_measurable_lem {X : Type*} [ConvexMeasureNs1358 X] (x : X) : ℝ := dist x 0

section IsFinrankClosedConvexExistsPred
variable {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
theorem convex_measure_eq_lem_5818 (x y : Y) : CoreArithmeticNs3666.tensorLiouvilleDef_126 x y = CoreArithmeticNs3666.tensorLiouvilleDef_126 y x := by
  exact CoreArithmeticNs3666.convex_measure_eq_lem_500 x y
theorem convex_measure_eq_lem_1876 (x y : Y) : dist x y ^ 2 = CoreArithmeticNs3666.tensorLiouvilleDef_126 x x + CoreArithmeticNs3666.tensorLiouvilleDef_126 y y - 2 * CoreArithmeticNs3666.tensorLiouvilleDef_126 x y := by
  rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
theorem convex_measure_eq_lem_854 (t : ℝ≥0) (x y : Y) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (t • x) y = t * CoreArithmeticNs3666.tensorLiouvilleDef_126 x y := by
  exact CoreArithmeticNs3666.convex_measure_eq_lem_1146 t x y
theorem convex_measure_eq_lem_5188 (x y : Y) : CoreArithmeticNs3666.box x y = CoreArithmeticNs3666.box y x := by
  exact CoreArithmeticNs3666.convex_measure_eq_lem_5090 x y
theorem convex_measure_eq_lem_1266 (x : Y) : CoreArithmeticNs3666.box x 0 = x := by
  exact CoreArithmeticNs3666.convex_measure_eq_lem_2852 x
theorem convex_measure_eq_lem_3068 (t : ℝ≥0) (x y : Y) : t • CoreArithmeticNs3666.box x y = CoreArithmeticNs3666.box (t • x) (t • y) := by
  exact CoreArithmeticNs3666.convex_measure_eq_lem_5054 t x y
theorem convex_measure_eq_lem_7360 (s t : ℝ≥0) (x : Y) : CoreArithmeticNs3666.box (s • x) (t • x) = (s + t) • x := by
  exact CoreArithmeticNs3666.convex_measure_mem_lem_142 s t x
theorem convex_measure_eq_lem_5670 (x y : Y) : CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box x y) (CoreArithmeticNs3666.box x y) =
    CoreArithmeticNs3666.tensorLiouvilleDef_126 x x + CoreArithmeticNs3666.tensorLiouvilleDef_126 y y + 2 * CoreArithmeticNs3666.tensorLiouvilleDef_126 x y := by
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_le_lem_3988, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
theorem convex_measure_le_lem_4240 (x y y' : Y) : dist (CoreArithmeticNs3666.box x y) (CoreArithmeticNs3666.box x y') ≤ dist y y' := by
  have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 x y x y'
  rwa [dist_self, zero_add] at h
end IsFinrankClosedConvexExistsPred

@[reducible] noncomputable def ConvexMeasureNs1358.convexMeasureDef {Y : Type*} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, CoreArithmeticNs3666.box x y ∈ S) :
    ConvexMeasureNs1358 S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨CoreArithmeticNs3666.box x.1 y.1, hb _ x.2 _ y.2⟩
  tensorLiouvilleDef_126 x y := CoreArithmeticNs3666.tensorLiouvilleDef_126 x.1 y.1
  convex_measure_eq_lem_500 x y := convex_measure_eq_lem_5818 x.1 y.1
  integral_eq_lem_174 x y := convex_measure_eq_lem_1876 x.1 y.1
  zero_smul' x := Subtype.ext (CoreArithmeticNs3666.zero_smul' x.1)
  convex_measure_le_lem_1476 t x y := convex_measure_eq_lem_854 t x.1 y.1
  prop_fld_1086 z x y := CoreArithmeticNs3666.convex_measure_le_lem_3684 z.1 x.1 y.1
  convex_measure_eq_lem_5090 x y := Subtype.ext (convex_measure_eq_lem_5188 x.1 y.1)
  convex_measure_eq_lem_2852 x := Subtype.ext (convex_measure_eq_lem_1266 x.1)
  convex_measure_eq_lem_5054 t x y := Subtype.ext (convex_measure_eq_lem_3068 t x.1 y.1)
  artin_galois_eq_lem_3140 s t x := Subtype.ext (convex_measure_eq_lem_7360 s t x.1)
  prop_fld_1570 x y := convex_measure_eq_lem_5670 x.1 y.1
  prop_fld_840 x y y' := convex_measure_le_lem_4240 x.1 y.1 y'.1

namespace ConvexMeasureNs1358
variable {X : Type*} [ConvexMeasureNs1358 X]
@[simp] theorem convex_measure_eq_zero_lem_468 (x : X) : tensorLiouvilleDef_126 0 x = 0 := by
  have h := convex_measure_le_lem_1476 (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem convex_measure_eq_zero_lem_1076 (x : X) : tensorLiouvilleDef_126 x 0 = 0 := by
  rw [convex_measure_eq_lem_500]
  exact convex_measure_eq_zero_lem_468 x
theorem finrank_abs_zmod_eq_lem (x : X) : norm_integral_eq_of_measurable_lem x ^ 2 = tensorLiouvilleDef_126 x x := by
  have h := integral_eq_lem_174 x 0
  simp only [convex_measure_eq_zero_lem_1076, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem convex_measure_eq_zero_lem_698 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem convex_measure_eq_lem_5838 (t : ℝ≥0) (x y : X) : tensorLiouvilleDef_126 x (t • y) = t * tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_500 x (t • y), convex_measure_le_lem_1476, convex_measure_eq_lem_500 y x]
theorem integral_eq_lem_164 (x y : X) : tensorLiouvilleDef_126 x y = (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - dist x y ^ 2) / 2 := by
  have h := integral_eq_lem_174 x y
  rw [finrank_abs_zmod_eq_lem, finrank_abs_zmod_eq_lem]
  linarith
theorem abs_le_lem_606 (x y : X) : |tensorLiouvilleDef_126 x y| ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem y := by
  have mvpoly_poly_ideal_exists_lem_42 : dist x y ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := dist_triangle_right x y 0
  have h_step_hyp_8128 : |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have hy : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have h_step_hyp_43134 : dist x y ^ 2 ≤ (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) ^ 2 := pow_le_pow_left₀ hd mvpoly_poly_ideal_exists_lem_42 2
  have h_le_hyp_616 : (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h_step_hyp_8128 2
  rw [integral_eq_lem_164, abs_le]
  constructor <;> nlinarith
theorem convex_measure_eq_zero_lem (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, integral_eq_lem_174, integral_eq_lem_174, convex_measure_le_lem_1476, convex_measure_le_lem_1476, convex_measure_eq_lem_5838, convex_measure_eq_lem_5838, convex_measure_le_lem_1476, convex_measure_eq_lem_5838]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem convex_measure_eq_lem_6884 (t : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (t • x) = t * norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem
  conv_lhs => rw [← convex_measure_eq_zero_lem_698 (X := X) t]
  exact convex_measure_eq_zero_lem t x 0
theorem abs_le_lem_2030 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * norm_integral_eq_of_measurable_lem x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * norm_integral_eq_of_measurable_lem x) ^ 2 := by
    rw [mul_pow, sq_abs, finrank_abs_zmod_eq_lem, integral_eq_lem_174]
    simp only [convex_measure_le_lem_1476, convex_measure_eq_lem_5838]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem convex_measure_le_lem_3238 (x y y' : X) : tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' ≤ norm_integral_eq_of_measurable_lem x * dist y y' := by
  set d := dist y y'
  set K := tensorLiouvilleDef_126 y y + 2 * norm_integral_eq_of_measurable_lem y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' - norm_integral_eq_of_measurable_lem x * d)) ≤ K := by
    intro t
    have h_eq_hyp_6180 : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg h_eq_hyp_6180 2
    have h_norm_le_hyp_172 : dist (t • x) y ≤ t * norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y :=
      calc dist (t • x) y ≤ norm_integral_eq_of_measurable_lem (t • x) + norm_integral_eq_of_measurable_lem y := dist_triangle_right _ _ _
        _ = t * norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by rw [convex_measure_eq_lem_6884]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ tensorLiouvilleDef_126 y' y' := by rw [← finrank_abs_zmod_eq_lem]; positivity
    have hmul : dist (t • x) y * d ≤ (t * norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) * d := mul_le_mul_of_nonneg_right h_norm_le_hyp_172 hd
    rw [add_sq, integral_eq_lem_174 (t • x) y, integral_eq_lem_174 (t • x) y', convex_measure_le_lem_1476 t x y, convex_measure_le_lem_1476 t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' - norm_integral_eq_of_measurable_lem x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (tensorLiouvilleDef_126 x y - tensorLiouvilleDef_126 x y' - norm_integral_eq_of_measurable_lem x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem convex_measure_le_lem_1202 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [convex_measure_eq_lem_5090 x y, convex_measure_eq_lem_5090 x' y]
    exact prop_fld_840 y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := prop_fld_840 x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem convex_measure_le_lem_4016 (x y : X) : dist x (x ⊞ y) ≤ norm_integral_eq_of_measurable_lem y := by
  have h := prop_fld_840 x 0 y
  rw [convex_measure_eq_lem_2852, dist_comm (0 : X) y] at h
  exact h
theorem combinatoricsGraphDef_36 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have prod_prop_lem := prop_fld_1086 z x y
  simp only [integral_eq_lem_174, convex_measure_le_lem_1476, convex_measure_eq_lem_5838, prop_fld_1570]
  push_cast
  nlinarith
theorem cont_eq_lem_206 : Continuous fun p : X × X => tensorLiouvilleDef_126 p.1 p.2 := by
  have h : (fun p : X × X => tensorLiouvilleDef_126 p.1 p.2) = fun p => (norm_integral_eq_of_measurable_lem p.1 ^ 2 + norm_integral_eq_of_measurable_lem p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact integral_eq_lem_164 p.1 p.2
  rw [h]
  fun_prop
theorem convex_measure_le_of_cont_lem_2 : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => convex_measure_le_lem_1202 q.1 p.1 q.2 p.2) hlim
theorem cont_abs_eq_lem_16 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm_integral_eq_of_measurable_lem p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [convex_measure_eq_zero_lem, abs_le_lem_2030] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm_integral_eq_of_measurable_lem p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * norm_integral_eq_of_measurable_lem p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end ConvexMeasureNs1358

structure ConvexMeasureNs994 (X : Type*) [ConvexMeasureNs1358 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  combinatorics_graph_eq_lem_6112 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  convex_measure_eq_of_zmod_lem_578 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  sum_eq_lem_1476 : ∀ a b, tensorLiouvilleDef_126 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace ConvexMeasureNs994
variable {X : Type*} [ConvexMeasureNs1358 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : ConvexMeasureNs994 X ι Γ)
theorem sum_eq_zero_lem_160 : c.comb 0 = 0 := by
  have h := c.convex_measure_eq_of_zmod_lem_578 0 0
  rw [zero_smul, ConvexMeasureNs1358.zero_smul'] at h
  exact h
theorem sum_eq_lem_908 (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * tensorLiouvilleDef_126 (c.comb a) (c.comb b) = tensorLiouvilleDef_126 (c.comb a) (c.comb b) + tensorLiouvilleDef_126 (c.comb b) (c.comb a) := by
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_500 (c.comb b) (c.comb a)]
    ring
  rw [ConvexMeasureNs1358.integral_eq_lem_174, hsym]
  simp only [c.sum_eq_lem_1476, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem cont_sum_eq_lem_4 : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have sumDef_264 : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.sum_eq_lem_908, Real.sqrt_sq dist_nonneg]
  rw [sumDef_264]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem sum_eq_lem_568 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    tensorLiouvilleDef_126 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * tensorLiouvilleDef_126 (c.comb (e k)) (c.comb a) := by
  simp only [c.sum_eq_lem_1476, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem sum_eq_lem_274 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : ConvexMeasureNs994 X κ fun k l => tensorLiouvilleDef_126 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have matrix_linear_le_lem_250 : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.combinatorics_graph_eq_lem_6112]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have supp_deg_mem_lem : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.convex_measure_eq_of_zmod_lem_578]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, tensorLiouvilleDef_126 (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * tensorLiouvilleDef_126 (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.sum_eq_lem_568]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_500, c.sum_eq_lem_568, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_500]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), matrix_linear_le_lem_250, supp_deg_mem_lem, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end ConvexMeasureNs994

end PlacedTensorLiouville.Heights
