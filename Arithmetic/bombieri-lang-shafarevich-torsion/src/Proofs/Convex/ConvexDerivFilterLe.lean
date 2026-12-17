module

public import Proofs.Convex.ConvexDerivFilterEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs1909

theorem aux_le_lem_9604 {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hg.slope_le_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one) hr' hr.1 hm
  have h1 := hg.le_slope_of_hasDerivAt hr' (Set.right_mem_Icc.2 zero_le_one) hr.2 hm
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hr.1)] at h0
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hr.2)] at h1
  constructor <;> linarith

variable {P : Type} (G : AuxNs4435 P)

theorem aux_lem_4934 (a b q : P) : G.d q (G.aux_sym_3431 a b 0) = G.d q a := by
  have h := (G.d_interpolate_eq a b 0 (Set.left_mem_Icc.2 zero_le_one)).1
  have h1 := G.aux_le_lem_7654 q a (G.aux_sym_3431 a b 0)
  have h2 := G.aux_le_lem_7654 q (G.aux_sym_3431 a b 0) a
  rw [G.aux_sym_336 (G.aux_sym_3431 a b 0)] at h2
  linarith

theorem aux_eq_lem_15800 (a b q : P) : G.d q (G.aux_sym_3431 a b 1) = G.d q b := by
  have h := (G.d_interpolate_eq a b 1 (Set.right_mem_Icc.2 zero_le_one)).2
  have h1 := G.aux_le_lem_7654 q b (G.aux_sym_3431 a b 1)
  have h2 := G.aux_le_lem_7654 q (G.aux_sym_3431 a b 1) b
  rw [G.aux_sym_336 b] at h1
  linarith

private theorem aux_le_lem_7024 (a b q : P) {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aux_sym_3431 a b ((1 - t) * x + t * y)) ^ 2 ≤ (1 - t) * G.d q (G.aux_sym_3431 a b x) ^ 2 +
      t * G.d q (G.aux_sym_3431 a b y) ^ 2 - t * (1 - t) * ((x - y) * G.d a b) ^ 2 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hs : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hx hy ht' ht.1 (by ring)
  have h := G.aux_decl_458 (x := G.aux_sym_3431 a b x) (v := G.aux_sym_3431 a b y) (c := G.aux_sym_3431 a b ((1 - t) * x + t * y)) ht ?_ ?_ q
  · rw [G.aux_eq_lem_8821 a b hx hy, mul_pow, sq_abs, ← mul_pow] at h
    simpa only [G.aux_sym_336 q] using h
  · rw [G.aux_eq_lem_8821 a b hx hs, G.aux_eq_lem_8821 a b hx hy, show x - ((1 - t) * x + t * y) = t * (x - y) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [G.aux_eq_lem_8821 a b hs hy, G.aux_eq_lem_8821 a b hx hy, show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring,
      abs_mul, abs_of_nonneg ht', mul_assoc]

theorem convex_lem_19 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aux_sym_3431 a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc .., fun x hx y hy u t hu ht hut => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  have := aux_le_lem_7024 G a b q hx hy ⟨ht, sub_nonneg.1 hu⟩
  simp only [smul_eq_mul]
  linarith

theorem le_of_deriv_lem_2 (a b q : P) {r k : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r) :
    G.d q (G.aux_sym_3431 a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.aux_sym_3431 a b r) * k) * (r * G.d a b) ≤ G.d q a ^ 2 ∧
    G.d q (G.aux_sym_3431 a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 - 2 * (G.d q (G.aux_sym_3431 a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  have h := aux_le_lem_9604 (convex_lem_19 G a b q) hr
    ((hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2))
  simp only [aux_lem_4934, aux_eq_lem_15800] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem aux_lem_32321 {a b q : P} {r : ℝ} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r) :
    ∃ k, HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r :=
  ⟨-(deriv (fun s => G.d q (G.aux_sym_3431 a b s)) r / G.d a b), by
    rw [neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩

theorem aux_lem_13343 {k : ℝ} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  refine ⟨Real.arccos k, ⟨Real.arccos_pos.2 h2, ?_⟩, Real.cos_arccos h1.le h2.le⟩
  exact (Real.arccos_le_pi k).lt_of_ne fun h => h1.not_ge (Real.arccos_eq_pi.1 h)

end aux_sym_4249.AuxNs1909
