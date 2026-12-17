module

public import Proofs.Convex.ConvexDerivFilterLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs1909

variable {P : Type} (G : AuxNs4435 P)

def AuxNs1658 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.aux_sym_3431 a b r) →
    HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem AuxNs1658.aux_sym_2356 (h : AuxNs1658 G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r) :
    G.d q (G.aux_sym_3431 a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.aux_sym_1976 q (G.aux_sym_3431 a b r)).eq_or_lt with h0 | h0
  · have h1 := G.aux_le_lem_7654 a q (G.aux_sym_3431 a b r)
    rw [(G.d_interpolate_eq a b r (Set.Ioo_subset_Icc_self hr)).1, G.aux_sym_336 a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := aux_lem_32321 G hab hd
  have ht := aux_le_lem_9604 (G.convex_lem_9 a b q) hr hk
  simp only [aux_lem_4934, aux_eq_lem_15800] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem AuxNs1658.aux_sym_5339 (h : AuxNs1658 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.aux_sym_1976 a b).eq_or_lt with hab | hab
  · have h1 := G.aux_le_lem_7654 q a (G.aux_sym_3431 a b s)
    rw [(G.d_interpolate_eq a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, h_step_29779⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.deriv_mem_lem_3 a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have h_step_16297 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.aux_le_lem_7654 q (G.aux_sym_3431 a b r) (G.aux_sym_3431 a b s)
  rw [G.aux_eq_lem_8821 a b (Set.Ioo_subset_Icc_self h_step_16297) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.aux_sym_2356 a b q h_step_16297 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem AuxNs1658.aux_sym_3439 (h : AuxNs1658 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.aux_le_lem_7654 p a b
  have aux_sym_6233 := G.aux_le_lem_7654 p b a
  rw [G.aux_sym_336 b a] at aux_sym_6233
  obtain ⟨s, hs, h_step_6912⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.aux_sym_1976 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.aux_sym_5339 a b p hs
  rw [← h_step_6912, max_self] at hp
  have hpq := G.aux_le_lem_7654 p (G.aux_sym_3431 a b s) q
  rw [G.aux_sym_336 (G.aux_sym_3431 a b s) q] at hpq
  rw [G.aux_sym_336 a p, G.aux_sym_336 b q, G.aux_sym_336 a q]
  rcases le_max_iff.1 (h.aux_sym_5339 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem aux_lem_33358 (h : ¬AuxNs1658 G) {O : AuxNs5159} (hG : G.AuxNs462 O) : HasMonotoneFlatCostWith O := by
  simp only [AuxNs1658, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := aux_lem_13343 hk
  obtain ⟨F, -, hF, -⟩ := G.aux_decl_892 a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end aux_sym_4249.AuxNs1909
