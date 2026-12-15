module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticSubset

@[expose] public section

open Filter Topology Set
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem core_arithmetic_mem_lem_742 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : CoreArithmeticNs390 x y t (polynomial_rings_eq_lem_2166 x y t) := fun z => convex_measure_le_lem_3406 x y z ht

theorem abelian_heights_iff_lem_62 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem convex_measure_mem_lem_296 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (polynomial_rings_eq_lem_2166 x y t) = t * dist x y :=
  (core_arithmetic_mem_lem_742 x y ht).left ht

theorem convex_measure_eq_lem_434 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (polynomial_rings_eq_lem_2166 x y t) y = (1 - t) * dist x y :=
  (core_arithmetic_mem_lem_742 x y ht).right ht

theorem abs_eq_lem_210 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y s) (polynomial_rings_eq_lem_2166 x y t) = |s - t| * dist x y := (core_arithmetic_mem_lem_742 x y hs).convex_measure_eq_lem_124 (core_arithmetic_mem_lem_742 x y ht) hs ht

theorem convex_measure_eq_lem_4812 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = polynomial_rings_eq_lem_2166 x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := convex_measure_le_lem_3406 x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem core_arithmetic_mem_lem_884 (x y : X) : polynomial_rings_eq_lem_2166 x y 0 = x := (convex_measure_eq_lem_4812 (by simp) (by simp) (by simp)).symm

theorem core_arithmetic_eq_lem_7786 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : polynomial_rings_eq_lem_2166 x y t = polynomial_rings_eq_lem_2166 y x (1 - t) := by
  refine convex_measure_eq_lem_4812 ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, convex_measure_eq_lem_434 x y ht, dist_comm]
  · rw [dist_comm, convex_measure_mem_lem_296 x y ht, dist_comm, sub_sub_cancel]

theorem convex_measure_le_lem_252 (x y : X) : mid x y = mid y x := by
  rw [mid, core_arithmetic_eq_lem_7786 x y abelian_heights_iff_lem_62, mid]
  norm_num

theorem tendsto_le_lem_12 (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from convex_measure_le_lem_3406 x y z abelian_heights_iff_lem_62]

theorem core_arithmetic_mem_lem_46 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem core_arithmetic_eq_lem_21676 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : polynomial_rings_eq_lem_2166 (polynomial_rings_eq_lem_2166 x y r) (polynomial_rings_eq_lem_2166 x y s) t = polynomial_rings_eq_lem_2166 x y ((1 - t) * r + t * s) := by
  have hu := core_arithmetic_mem_lem_46 hr hs ht
  refine (convex_measure_eq_lem_4812 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [abs_eq_lem_210 x y hr hu, abs_eq_lem_210 x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [abs_eq_lem_210 x y hu hs, abs_eq_lem_210 x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem convex_measure_eq_lem_4986 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (polynomial_rings_eq_lem_2166 x y t) = polynomial_rings_eq_lem_2166 (f x) (f y) t := by
  refine convex_measure_eq_lem_4812 ht ?_ ?_
  · simpa [h, convex_measure_mem_lem_296 x y ht] using hf.dist_le_mul x (polynomial_rings_eq_lem_2166 x y t)
  · simpa [h, convex_measure_eq_lem_434 x y ht] using hf.dist_le_mul (polynomial_rings_eq_lem_2166 x y t) y

theorem core_arithmetic_le_lem_2148 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := convex_measure_le_lem_3406 x y' (polynomial_rings_eq_lem_2166 x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3406 x y y' ht) ht.1
  rw [dist_comm _ x, convex_measure_mem_lem_296 x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem convex_measure_le_lem_1080 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := core_arithmetic_le_lem_2148 x y y' ht
  have h₂ := core_arithmetic_le_lem_2148 y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← core_arithmetic_eq_lem_7786 x y' ht, ← core_arithmetic_eq_lem_7786 x' y' ht] at h₂
  linarith [dist_triangle (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x y' t) (polynomial_rings_eq_lem_2166 x' y' t)]

theorem tendsto_eq_lem_56 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => polynomial_rings_eq_lem_2166 (x i) (y i) (t i)) l (𝓝 (polynomial_rings_eq_lem_2166 a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← abs_eq_lem_210 a b (h i) hτ]
  linarith [convex_measure_le_lem_1080 (x i) (y i) a b (h i), dist_triangle (polynomial_rings_eq_lem_2166 (x i) (y i) (t i)) (polynomial_rings_eq_lem_2166 a b (t i)) (polynomial_rings_eq_lem_2166 a b τ)]

theorem core_arithmetic_le_lem_1018 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3406 x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3406 x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (polynomial_rings_eq_lem_2166 x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (polynomial_rings_eq_lem_2166 x' y t) - t * dist y' (polynomial_rings_eq_lem_2166 x' y t))]

theorem convex_measure_le_lem_1256 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := core_arithmetic_le_lem_1018 a b d c abelian_heights_iff_lem_62
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem convexMeasureDef_116 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := core_arithmetic_le_lem_1018 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
