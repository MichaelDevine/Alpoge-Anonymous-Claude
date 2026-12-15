module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticSubsetPart2

@[expose] public section

open Filter Topology Set
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

private theorem core_arithmetic_mem_lem_146 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem core_arithmetic_mem_lem_742 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : CoreArithmeticNs390 x y t (polynomial_rings_eq_lem_2166 x y t) :=
  fun z => convex_measure_le_lem_3406 x y z ht

theorem abelian_heights_iff_lem_62 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem convex_measure_mem_lem_296 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (polynomial_rings_eq_lem_2166 x y t) = t * dist x y := (core_arithmetic_mem_lem_742 x y ht).left ht

theorem convex_measure_eq_lem_434 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) y = (1 - t) * dist x y := (core_arithmetic_mem_lem_742 x y ht).right ht

theorem abs_eq_lem_210 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y s) (polynomial_rings_eq_lem_2166 x y t) = |s - t| * dist x y :=
  (core_arithmetic_mem_lem_742 x y hs).convex_measure_eq_lem_124 (core_arithmetic_mem_lem_742 x y ht) hs ht

theorem convex_measure_eq_lem_4812 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = polynomial_rings_eq_lem_2166 x y t := by
  have h := convex_measure_le_lem_3406 x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := polynomial_rings_eq_lem_2166 x y t)])

theorem core_arithmetic_mem_lem_884 (x y : X) : polynomial_rings_eq_lem_2166 x y 0 = x :=
  (convex_measure_eq_lem_4812 ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem core_arithmetic_eq_lem_7786 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : polynomial_rings_eq_lem_2166 x y t = polynomial_rings_eq_lem_2166 y x (1 - t) :=
  convex_measure_eq_lem_4812 (core_arithmetic_mem_lem_146 ht)
    (le_of_eq (by rw [dist_comm y, convex_measure_eq_lem_434 x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, convex_measure_mem_lem_296 x y ht, sub_sub_cancel, dist_comm y x]))

theorem convex_measure_le_lem_252 (x y : X) : mid x y = mid y x := by
  show polynomial_rings_eq_lem_2166 x y (1 / 2) = polynomial_rings_eq_lem_2166 y x (1 / 2)
  rw [core_arithmetic_eq_lem_7786 x y abelian_heights_iff_lem_62]; norm_num

theorem tendsto_le_lem_12 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (convex_measure_le_lem_3406 x y z abelian_heights_iff_lem_62).trans_eq (by ring)

theorem core_arithmetic_mem_lem_46 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem core_arithmetic_eq_lem_21676 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : polynomial_rings_eq_lem_2166 (polynomial_rings_eq_lem_2166 x y r) (polynomial_rings_eq_lem_2166 x y s) t = polynomial_rings_eq_lem_2166 x y ((1 - t) * r + t * s) := by
  have h1 := convex_measure_le_lem_3406 (polynomial_rings_eq_lem_2166 x y r) (polynomial_rings_eq_lem_2166 x y s) x ht
  have h2 := convex_measure_le_lem_3406 (polynomial_rings_eq_lem_2166 x y r) (polynomial_rings_eq_lem_2166 x y s) y ht
  simp only [abs_eq_lem_210 x y hr hs, mul_pow, sq_abs, convex_measure_mem_lem_296 x y hr,
    convex_measure_mem_lem_296 x y hs, dist_comm y, convex_measure_eq_lem_434 x y hr, convex_measure_eq_lem_434 x y hs] at h1 h2
  have hu := core_arithmetic_mem_lem_46 hr hs ht
  refine convex_measure_eq_lem_4812 hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem convex_measure_eq_lem_4986 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (polynomial_rings_eq_lem_2166 x y t) = polynomial_rings_eq_lem_2166 (f x) (f y) t :=
  convex_measure_eq_lem_4812 ht ((hf.dist_le_mul _ _).trans (by simp [convex_measure_mem_lem_296 x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [convex_measure_eq_lem_434 x y ht, h]))

theorem core_arithmetic_le_lem_2148 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x y' t) ≤ t * dist y y' := by
  have h1 := convex_measure_le_lem_3406 x y (polynomial_rings_eq_lem_2166 x y' t) ht
  have h2 := convex_measure_le_lem_3406 x y' y ht
  rw [dist_comm (polynomial_rings_eq_lem_2166 x y' t) x, convex_measure_mem_lem_296 x y' ht, dist_comm (polynomial_rings_eq_lem_2166 x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := polynomial_rings_eq_lem_2166 x y' t) (y := polynomial_rings_eq_lem_2166 x y t)]

theorem convex_measure_le_lem_1080 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := core_arithmetic_le_lem_2148 y' x x' (core_arithmetic_mem_lem_146 ht)
  rw [← core_arithmetic_eq_lem_7786 x y' ht, ← core_arithmetic_eq_lem_7786 x' y' ht] at h
  linarith [dist_triangle (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x y' t) (polynomial_rings_eq_lem_2166 x' y' t), core_arithmetic_le_lem_2148 x y y' ht]

theorem tendsto_eq_lem_56 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => polynomial_rings_eq_lem_2166 (x i) (y i) (t i)) l (𝓝 (polynomial_rings_eq_lem_2166 a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (polynomial_rings_eq_lem_2166 (x i) (y i) (t i)) (polynomial_rings_eq_lem_2166 a b (t i)) (polynomial_rings_eq_lem_2166 a b τ), (h i).1,
      (h i).2, convex_measure_le_lem_1080 (x i) (y i) a b (h i), abs_eq_lem_210 a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem core_arithmetic_le_lem_1018 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := convex_measure_le_lem_3406 x' y x ht
  have matrix_linear_eq_zero_lem_508 := convex_measure_le_lem_3406 x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at matrix_linear_eq_zero_lem_508
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (polynomial_rings_eq_lem_2166 x' y t)) 2
  have matrix_linear_exists_lem_1318 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq matrix_linear_exists_lem_1318, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_508 ht.1,
    sq_nonneg ((1 - t) * dist x (polynomial_rings_eq_lem_2166 x' y t) - t * dist y' (polynomial_rings_eq_lem_2166 x' y t))]

theorem convex_measure_le_lem_1256 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := core_arithmetic_le_lem_1018 a b d c abelian_heights_iff_lem_62
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem convexMeasureDef_116 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := core_arithmetic_le_lem_1018 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
