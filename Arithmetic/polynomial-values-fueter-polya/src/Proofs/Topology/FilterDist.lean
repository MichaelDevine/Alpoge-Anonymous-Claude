module

public import Proofs.Topology.TendstoNhdsFilter9

@[expose] public section

open Filter Topology Set
namespace aux_sym_4249.AuxNs355.AuxNs2922
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

def AuxNs458 (z x y : X) (t : ℝ) : Prop :=
  dist z (aux_sym_3431 x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem AuxNs458.symm {z x y : X} {t : ℝ} (h : AuxNs458 z x y t) (ht : t ∈ Icc (0:ℝ) 1) : AuxNs458 z y x (1 - t) := by
  rw [AuxNs458, ← aux_eq_lem_5034 x y ht, h, dist_comm y x]
  ring

theorem AuxNs458.aux_sym_224 {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    AuxNs458 z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := aux_eq_lem_13954 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [aux_eq_lem_10902, mul_zero, zero_add] at e
  have aux_sym_7077 := dist_le_lem_306 x (aux_sym_3431 x y t) z hr
  rw [e, h, dist_eq_lem_81 x y ht] at aux_sym_7077
  exact le_antisymm (dist_le_lem_306 x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem AuxNs458.all {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    AuxNs458 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.aux_sym_224 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).aux_sym_224 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem AuxNs458.aux_lem_35 {z x y : X} (h : AuxNs458 z x y (1 / 2)) : AuxNs458 y z x (1 / 2) := by
  have aux_sym_4326 : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_le_lem_306 z x y aux_lem_11376) ?_
  rw [AuxNs458] at h
  have hzu := dist_eq_lem_81 z x aux_lem_11376
  have hxu := dist_eq_lem_7 z x aux_lem_11376
  generalize aux_sym_3431 z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_le_lem_306 u y z aux_sym_4326
  have hx := dist_le_lem_306 u y x aux_sym_4326
  have hy := dist_eq_lem_7 u y aux_sym_4326
  generalize aux_sym_3431 u y (1 / 3) = q at hz hx hy
  have hq := dist_le_lem_306 x y q aux_lem_11376
  have h_step_35581 := dist_triangle z q (aux_sym_3431 x y (1 / 2))
  have hP : 0 ≤ dist z (aux_sym_3431 x y (1 / 2)) := dist_nonneg
  generalize aux_sym_3431 x y (1 / 2) = p at h hq h_step_35581 hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP h_step_35581 2
  have h_step_28292 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem aux_mem_lem_1594 : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem AuxNs458.aux_decl_301 {z x y : X} {τ t : ℝ} (h : AuxNs458 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    AuxNs458 y z x t := (h.all hτ aux_lem_11376).aux_lem_35.all aux_mem_lem_1594 ht

theorem dist_lem_14 {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : AuxNs458 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (aux_sym_3431 z x s) (aux_sym_3431 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : AuxNs458 y z x s := h.aux_decl_301 hτ hs
  have h₂ : AuxNs458 y z x (1 / 2 * s) := h.aux_decl_301 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := aux_eq_lem_13954 z x (left_mem_Icc.2 zero_le_one) hs aux_lem_11376
  rw [aux_eq_lem_10902, mul_zero, zero_add] at e
  have h₃ : AuxNs458 y z (aux_sym_3431 z x s) (1 / 2) := by
    rw [AuxNs458, e, h₂, h₁, dist_eq_lem_81 z x hs]
    ring
  have h₄ := (h₃.aux_decl_301 aux_mem_lem_1594 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [AuxNs458, ← aux_eq_lem_5034 z y ht, dist_comm (aux_sym_3431 z x s) y, h₁, dist_comm (aux_sym_3431 z x s) z,
    dist_eq_lem_81 z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end aux_sym_4249.AuxNs355.AuxNs2922
