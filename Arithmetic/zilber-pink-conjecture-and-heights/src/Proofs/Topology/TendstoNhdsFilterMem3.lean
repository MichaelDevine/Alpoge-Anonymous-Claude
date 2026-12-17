module

public import Proofs.Measure.MeasureFilterDistLe
public import Proofs.Topology.EventuallyFilterContinuousSubset

@[expose] public section

open Filter Topology Set
namespace aux_sym_4249.AuxNs355.AuxNs2922
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

private theorem aux_mem_lem_271 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem aux_lem_19103 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : AuxNs744 x y t (aux_sym_3431 x y t) :=
  fun z => dist_le_lem_306 x y z ht

theorem aux_lem_11376 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_eq_lem_81 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (aux_sym_3431 x y t) = t * dist x y := (aux_lem_19103 x y ht).left ht

theorem dist_eq_lem_7 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y t) y = (1 - t) * dist x y := (aux_lem_19103 x y ht).right ht

theorem dist_eq_lem_18 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y s) (aux_sym_3431 x y t) = |s - t| * dist x y :=
  (aux_lem_19103 x y hs).aux_lem_575 (aux_lem_19103 x y ht) hs ht

theorem eq_of_dist_lem_12 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = aux_sym_3431 x y t := by
  have h := dist_le_lem_306 x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := aux_sym_3431 x y t)])

theorem aux_eq_lem_10902 (x y : X) : aux_sym_3431 x y 0 = x :=
  (eq_of_dist_lem_12 ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem aux_eq_lem_5034 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : aux_sym_3431 x y t = aux_sym_3431 y x (1 - t) :=
  eq_of_dist_lem_12 (aux_mem_lem_271 ht)
    (le_of_eq (by rw [dist_comm y, dist_eq_lem_7 x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, dist_eq_lem_81 x y ht, sub_sub_cancel, dist_comm y x]))

theorem aux_eq_lem_957 (x y : X) : mid x y = mid y x := by
  show aux_sym_3431 x y (1 / 2) = aux_sym_3431 y x (1 / 2)
  rw [aux_eq_lem_5034 x y aux_lem_11376]; norm_num

theorem dist_le_lem_113 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (dist_le_lem_306 x y z aux_lem_11376).trans_eq (by ring)

theorem aux_mem_lem_47 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem aux_eq_lem_13954 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : aux_sym_3431 (aux_sym_3431 x y r) (aux_sym_3431 x y s) t = aux_sym_3431 x y ((1 - t) * r + t * s) := by
  have h1 := dist_le_lem_306 (aux_sym_3431 x y r) (aux_sym_3431 x y s) x ht
  have h2 := dist_le_lem_306 (aux_sym_3431 x y r) (aux_sym_3431 x y s) y ht
  simp only [dist_eq_lem_18 x y hr hs, mul_pow, sq_abs, dist_eq_lem_81 x y hr,
    dist_eq_lem_81 x y hs, dist_comm y, dist_eq_lem_7 x y hr, dist_eq_lem_7 x y hs] at h1 h2
  have hu := aux_mem_lem_47 hr hs ht
  refine eq_of_dist_lem_12 hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem eq_of_dist_lem_13 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (aux_sym_3431 x y t) = aux_sym_3431 (f x) (f y) t :=
  eq_of_dist_lem_12 ht ((hf.dist_le_mul _ _).trans (by simp [dist_eq_lem_81 x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [dist_eq_lem_7 x y ht, h]))

theorem dist_le_lem_119 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y t) (aux_sym_3431 x y' t) ≤ t * dist y y' := by
  have h1 := dist_le_lem_306 x y (aux_sym_3431 x y' t) ht
  have h2 := dist_le_lem_306 x y' y ht
  rw [dist_comm (aux_sym_3431 x y' t) x, dist_eq_lem_81 x y' ht, dist_comm (aux_sym_3431 x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := aux_sym_3431 x y' t) (y := aux_sym_3431 x y t)]

theorem dist_le_lem_92 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y t) (aux_sym_3431 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := dist_le_lem_119 y' x x' (aux_mem_lem_271 ht)
  rw [← aux_eq_lem_5034 x y' ht, ← aux_eq_lem_5034 x' y' ht] at h
  linarith [dist_triangle (aux_sym_3431 x y t) (aux_sym_3431 x y' t) (aux_sym_3431 x' y' t), dist_le_lem_119 x y y' ht]

theorem tendsto_nhds_of_filter_lem_2 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => aux_sym_3431 (x i) (y i) (t i)) l (𝓝 (aux_sym_3431 a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (aux_sym_3431 (x i) (y i) (t i)) (aux_sym_3431 a b (t i)) (aux_sym_3431 a b τ), (h i).1,
      (h i).2, dist_le_lem_92 (x i) (y i) a b (h i), dist_eq_lem_18 a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem dist_le_lem_48 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := dist_le_lem_306 x' y x ht
  have aux_sym_3668 := dist_le_lem_306 x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at aux_sym_3668
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (aux_sym_3431 x' y t)) 2
  have aux_sym_9449 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq aux_sym_9449, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left aux_sym_3668 ht.1,
    sq_nonneg ((1 - t) * dist x (aux_sym_3431 x' y t) - t * dist y' (aux_sym_3431 x' y t))]

theorem aux_sym_3439 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := dist_le_lem_48 a b d c aux_lem_11376
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem aux_sym_1413 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := dist_le_lem_48 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end aux_sym_4249.AuxNs355.AuxNs2922
