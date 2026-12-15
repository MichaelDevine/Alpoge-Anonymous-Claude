module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.Plane

theorem convex_measure_le_of_convex_has_deriv_lem {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hg.slope_le_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one) hr' hr.1 hm
  have h1 := hg.le_slope_of_hasDerivAt hr' (Set.right_mem_Icc.2 zero_le_one) hr.2 hm
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hr.1)] at h0
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hr.2)] at h1
  constructor <;> linarith

variable {P : Type} (G : ConvexMeasureNs1390 P)

theorem convex_measure_eq_lem_1182 (a b q : P) : G.d q (G.polynomial_rings_eq_lem_2166 a b 0) = G.d q a := by
  have h := (G.prop_fld_1826 a b 0 (Set.left_mem_Icc.2 zero_le_one)).1
  have h1 := G.tensor_liouville_le_lem_212 q a (G.polynomial_rings_eq_lem_2166 a b 0)
  have h2 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b 0) a
  rw [G.log_card_ne_zero_lem (G.polynomial_rings_eq_lem_2166 a b 0)] at h2
  linarith

theorem convex_measure_eq_lem_7322 (a b q : P) : G.d q (G.polynomial_rings_eq_lem_2166 a b 1) = G.d q b := by
  have h := (G.prop_fld_1826 a b 1 (Set.right_mem_Icc.2 zero_le_one)).2
  have h1 := G.tensor_liouville_le_lem_212 q b (G.polynomial_rings_eq_lem_2166 a b 1)
  have h2 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b 1) b
  rw [G.log_card_ne_zero_lem b] at h1
  linarith

private theorem convex_measure_le_lem_2846 (a b q : P) {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 a b ((1 - t) * x + t * y)) ^ 2 ≤ (1 - t) * G.d q (G.polynomial_rings_eq_lem_2166 a b x) ^ 2 +
      t * G.d q (G.polynomial_rings_eq_lem_2166 a b y) ^ 2 - t * (1 - t) * ((x - y) * G.d a b) ^ 2 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hs : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hx hy ht' ht.1 (by ring)
  have h := G.combinatoricsGraphDef_36 (x := G.polynomial_rings_eq_lem_2166 a b x) (v := G.polynomial_rings_eq_lem_2166 a b y) (c := G.polynomial_rings_eq_lem_2166 a b ((1 - t) * x + t * y)) ht ?_ ?_ q
  · rw [G.abs_eq_lem_808 a b hx hy, mul_pow, sq_abs, ← mul_pow] at h
    simpa only [G.log_card_ne_zero_lem q] using h
  · rw [G.abs_eq_lem_808 a b hx hs, G.abs_eq_lem_808 a b hx hy, show x - ((1 - t) * x + t * y) = t * (x - y) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [G.abs_eq_lem_808 a b hs hy, G.abs_eq_lem_808 a b hx hy, show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring,
      abs_mul, abs_of_nonneg ht', mul_assoc]

theorem convex_eq_lem_24 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc .., fun x hx y hy u t hu ht hut => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  have := convex_measure_le_lem_2846 G a b q hx hy ⟨ht, sub_nonneg.1 hu⟩
  simp only [smul_eq_mul]
  linarith

theorem convex_measure_le_of_has_deriv_lem (a b q : P) {r k : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-k * G.d a b) r) :
    G.d q (G.polynomial_rings_eq_lem_2166 a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.polynomial_rings_eq_lem_2166 a b r) * k) * (r * G.d a b) ≤ G.d q a ^ 2 ∧
    G.d q (G.polynomial_rings_eq_lem_2166 a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 - 2 * (G.d q (G.polynomial_rings_eq_lem_2166 a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  have h := convex_measure_le_of_convex_has_deriv_lem (convex_eq_lem_24 G a b q) hr
    ((hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2))
  simp only [convex_measure_eq_lem_1182, convex_measure_eq_lem_7322] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem integral_le_of_convex_lem {a b q : P} {r : ℝ} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) r) :
    ∃ k, HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-k * G.d a b) r :=
  ⟨-(deriv (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) r / G.d a b), by
    rw [neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩

theorem convex_measure_le_lem_1712 {k : ℝ} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  refine ⟨Real.arccos k, ⟨Real.arccos_pos.2 h2, ?_⟩, Real.cos_arccos h1.le h2.le⟩
  exact (Real.arccos_le_pi k).lt_of_ne fun h => h1.not_ge (Real.arccos_eq_pi.1 h)

end PlacedTensorLiouville.Plane
