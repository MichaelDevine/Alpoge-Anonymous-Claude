module

public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticMem

@[expose] public section

open Filter Topology Set
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

def CoreArithmeticNs236 (z x y : X) (t : ℝ) : Prop :=
  dist z (polynomial_rings_eq_lem_2166 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem CoreArithmeticNs236.symm {z x y : X} {t : ℝ} (h : CoreArithmeticNs236 z x y t) (ht : t ∈ Icc (0:ℝ) 1) : CoreArithmeticNs236 z y x (1 - t) := by
  rw [CoreArithmeticNs236, ← core_arithmetic_eq_lem_7786 x y ht, h, dist_comm y x]
  ring

theorem CoreArithmeticNs236.core_arithmetic_le_lem_78 {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    CoreArithmeticNs236 z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := core_arithmetic_eq_lem_21676 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [core_arithmetic_mem_lem_884, mul_zero, zero_add] at e
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 x (polynomial_rings_eq_lem_2166 x y t) z hr
  rw [e, h, convex_measure_mem_lem_296 x y ht] at core_arithmetic_mem_lem_832
  exact le_antisymm (convex_measure_le_lem_3406 x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem CoreArithmeticNs236.all {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    CoreArithmeticNs236 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.core_arithmetic_le_lem_78 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).core_arithmetic_le_lem_78 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem CoreArithmeticNs236.core_arithmetic_mem_lem {z x y : X} (h : CoreArithmeticNs236 z x y (1 / 2)) : CoreArithmeticNs236 y z x (1 / 2) := by
  have matrix_det_eq_lem_112 : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (convex_measure_le_lem_3406 z x y abelian_heights_iff_lem_62) ?_
  rw [CoreArithmeticNs236] at h
  have hzu := convex_measure_mem_lem_296 z x abelian_heights_iff_lem_62
  have hxu := convex_measure_eq_lem_434 z x abelian_heights_iff_lem_62
  generalize polynomial_rings_eq_lem_2166 z x (1 / 2) = u at hzu hxu ⊢
  have hz := convex_measure_le_lem_3406 u y z matrix_det_eq_lem_112
  have hx := convex_measure_le_lem_3406 u y x matrix_det_eq_lem_112
  have hy := convex_measure_eq_lem_434 u y matrix_det_eq_lem_112
  generalize polynomial_rings_eq_lem_2166 u y (1 / 3) = q at hz hx hy
  have hq := convex_measure_le_lem_3406 x y q abelian_heights_iff_lem_62
  have h_eq_hyp_6180 := dist_triangle z q (polynomial_rings_eq_lem_2166 x y (1 / 2))
  have hP : 0 ≤ dist z (polynomial_rings_eq_lem_2166 x y (1 / 2)) := dist_nonneg
  generalize polynomial_rings_eq_lem_2166 x y (1 / 2) = p at h hq h_eq_hyp_6180 hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP h_eq_hyp_6180 2
  have h_eq_hyp_4880 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem core_arithmetic_mem_lem_756 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem CoreArithmeticNs236.core_arithmetic_prop_lem_40 {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    CoreArithmeticNs236 y z x t := (h.all hτ abelian_heights_iff_lem_62).core_arithmetic_mem_lem.all core_arithmetic_mem_lem_756 ht

theorem convex_measure_eq_lem_5480 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : CoreArithmeticNs236 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (polynomial_rings_eq_lem_2166 z x s) (polynomial_rings_eq_lem_2166 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : CoreArithmeticNs236 y z x s := h.core_arithmetic_prop_lem_40 hτ hs
  have h₂ : CoreArithmeticNs236 y z x (1 / 2 * s) := h.core_arithmetic_prop_lem_40 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := core_arithmetic_eq_lem_21676 z x (left_mem_Icc.2 zero_le_one) hs abelian_heights_iff_lem_62
  rw [core_arithmetic_mem_lem_884, mul_zero, zero_add] at e
  have h₃ : CoreArithmeticNs236 y z (polynomial_rings_eq_lem_2166 z x s) (1 / 2) := by
    rw [CoreArithmeticNs236, e, h₂, h₁, convex_measure_mem_lem_296 z x hs]
    ring
  have h₄ := (h₃.core_arithmetic_prop_lem_40 core_arithmetic_mem_lem_756 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [CoreArithmeticNs236, ← core_arithmetic_eq_lem_7786 z y ht, dist_comm (polynomial_rings_eq_lem_2166 z x s) y, h₁, dist_comm (polynomial_rings_eq_lem_2166 z x s) z,
    convex_measure_mem_lem_296 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
