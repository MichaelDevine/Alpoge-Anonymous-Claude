module

public import Proofs.Convex.ConvexDerivFilterLe2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs1909

variable {P : Type} (G : AuxNs4435 P)

def AuxNs1658 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.aux_sym_3431 a b r) →
    HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem AuxNs1658.aux_sym_2356 (h : AuxNs1658 G) (a b q : P) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r) :
    G.d q (G.aux_sym_3431 a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.aux_sym_3431 a b r) = 0
  · have := (G.d_interpolate_eq a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.aux_le_lem_7654 a q (G.aux_sym_3431 a b r)
    exact le_max_of_le_left (by linarith [G.aux_sym_336 a q])
  obtain ⟨k, hk⟩ := aux_lem_32321 G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.aux_sym_1976 _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := aux_le_lem_9604 (G.convex_lem_9 a b q) hr hk
  simp only [aux_lem_4934, aux_eq_lem_15800] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

theorem AuxNs1658.aux_sym_5339 (h : AuxNs1658 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.aux_sym_1976 a b).eq_or_lt with hab | hab
  · have := (G.d_interpolate_eq a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.aux_le_lem_7654 q a (G.aux_sym_3431 a b s)])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, h_step_25833, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.deriv_mem_lem_3 a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have aux_sym_8119 := h.aux_sym_2356 a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.aux_le_lem_7654 q (G.aux_sym_3431 a b r) (G.aux_sym_3431 a b s)
  rw [G.aux_eq_lem_8821 a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 aux_sym_8119 with h5 | h5 <;> [left; right] <;> linarith

theorem AuxNs1658.aux_sym_3439 (h : AuxNs1658 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.aux_sym_336 p a
  have := G.aux_sym_336 q a
  have := G.aux_sym_336 q b
  have := G.aux_sym_336 b a
  rcases (G.aux_sym_1976 a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.aux_le_lem_7654 p a q, G.aux_le_lem_7654 p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have h_step_52889 : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.aux_le_lem_7654 p a b]),
      le_of_mul_le_mul_right (by linarith [G.aux_le_lem_7654 p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.aux_sym_5339 a b p h_step_52889).trans (max_le le_rfl (by linarith))
  have hq := h.aux_sym_5339 a b q h_step_52889
  have := G.aux_le_lem_7654 p (G.aux_sym_3431 a b s) q
  have := G.aux_sym_336 (G.aux_sym_3431 a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem aux_lem_33358 (h : ¬AuxNs1658 G) {O : AuxNs5159} (hG : G.AuxNs462 O) : HasMonotoneFlatCostWith O := by
  unfold AuxNs1658 at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := aux_lem_13343 hk
  obtain ⟨F, -, hF, -⟩ := G.aux_decl_892 a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end aux_sym_4249.AuxNs1909
