module

public import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticMemPart2

@[expose] public section

open Filter Topology Set
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

def CoreArithmeticNs236 (z x y : X) (t : ℝ) : Prop :=
  dist z (polynomial_rings_eq_lem_2166 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem CoreArithmeticNs236.symm {z x y : X} {t : ℝ} (h : CoreArithmeticNs236 z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    CoreArithmeticNs236 z y x (1 - t) := by
  unfold CoreArithmeticNs236 at *
  rw [← core_arithmetic_eq_lem_7786 x y ht, h, dist_comm y x]
  ring

theorem CoreArithmeticNs236.core_arithmetic_le_lem_78 {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : CoreArithmeticNs236 z x y t := by
  have matrix_linear_exists_lem_1318 : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨matrix_linear_exists_lem_1318.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 matrix_linear_exists_lem_1318, (div_le_one matrix_linear_exists_lem_1318).2 hle, (div_mul_cancel₀ τ matrix_linear_exists_lem_1318.ne').symm⟩
  have hg : polynomial_rings_eq_lem_2166 x (polynomial_rings_eq_lem_2166 x y t) u = polynomial_rings_eq_lem_2166 x y (u * t) := by
    simpa [core_arithmetic_mem_lem_884] using core_arithmetic_eq_lem_21676 x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := convex_measure_le_lem_3406 x (polynomial_rings_eq_lem_2166 x y t) z ⟨hu0.le, hu1⟩
  unfold CoreArithmeticNs236 at *
  rw [hg, convex_measure_mem_lem_296 x y ht, h] at h2
  exact le_antisymm (convex_measure_le_lem_3406 x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem CoreArithmeticNs236.all {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : CoreArithmeticNs236 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.core_arithmetic_le_lem_78 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).core_arithmetic_le_lem_78 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma cont_tendsto_le_lem {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem core_arithmetic_mem_lem_756 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem CoreArithmeticNs236.core_arithmetic_mem_lem {z x y : X} (h : CoreArithmeticNs236 z x y (1 / 2)) : CoreArithmeticNs236 y z x (1 / 2) := by
  unfold CoreArithmeticNs236
  refine le_antisymm (convex_measure_le_lem_3406 z x y abelian_heights_iff_lem_62) ?_
  apply cont_tendsto_le_lem (K := dist y (polynomial_rings_eq_lem_2166 z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = polynomial_rings_eq_lem_2166 x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = polynomial_rings_eq_lem_2166 z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all core_arithmetic_mem_lem_756 ht'
  have hxp : dist x p = t * dist x y := hp ▸ convex_measure_mem_lem_296 x y ht'
  have hX := convex_measure_le_lem_3406 z p x abelian_heights_iff_lem_62
  have hL := convex_measure_le_lem_3406 x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ convex_measure_eq_lem_434 z p abelian_heights_iff_lem_62
  have hrn : dist r (polynomial_rings_eq_lem_2166 z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ core_arithmetic_le_lem_2148 z p x abelian_heights_iff_lem_62
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have h_step_hyp_48652 : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have h_eq_hyp_6180 : dist y r ≤ dist y (polynomial_rings_eq_lem_2166 z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (polynomial_rings_eq_lem_2166 z x (1 / 2)) r, dist_comm r (polynomial_rings_eq_lem_2166 z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg h_eq_hyp_6180 2, h_step_hyp_48652, hE]

theorem CoreArithmeticNs236.core_arithmetic_prop_lem_40 {z x y : X} {τ t : ℝ} (h : CoreArithmeticNs236 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : CoreArithmeticNs236 y z x t :=
  (h.all hτ abelian_heights_iff_lem_62).core_arithmetic_mem_lem.all core_arithmetic_mem_lem_756 ht

theorem convex_measure_eq_lem_5480 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : CoreArithmeticNs236 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (polynomial_rings_eq_lem_2166 z x s) (polynomial_rings_eq_lem_2166 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have det_eq_lem_132 : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : polynomial_rings_eq_lem_2166 z (polynomial_rings_eq_lem_2166 z x s) (1 / 2) = polynomial_rings_eq_lem_2166 z x (s / 2) := by
    simpa [core_arithmetic_mem_lem_884, div_eq_inv_mul] using
      core_arithmetic_eq_lem_21676 z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs abelian_heights_iff_lem_62
  have e2 : dist y (polynomial_rings_eq_lem_2166 z x s) ^ 2 = _ := h.core_arithmetic_prop_lem_40 hτ hs
  have hA : CoreArithmeticNs236 y z (polynomial_rings_eq_lem_2166 z x s) (1 / 2) := by
    have e1 : dist y (polynomial_rings_eq_lem_2166 z x (s / 2)) ^ 2 = _ := h.core_arithmetic_prop_lem_40 hτ det_eq_lem_132
    unfold CoreArithmeticNs236
    rw [hg, e1, e2, convex_measure_mem_lem_296 z x hs]
    ring
  have hR : dist (polynomial_rings_eq_lem_2166 z x s) (polynomial_rings_eq_lem_2166 y z (1 - t)) ^ 2 = _ :=
    hA.core_arithmetic_prop_lem_40 core_arithmetic_mem_lem_756 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [core_arithmetic_eq_lem_7786 z y ht, hR, dist_comm (polynomial_rings_eq_lem_2166 z x s) y, e2, dist_comm (polynomial_rings_eq_lem_2166 z x s) z,
    convex_measure_mem_lem_296 z x hs, dist_comm y z, dist_comm y x]
  ring

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs1706
