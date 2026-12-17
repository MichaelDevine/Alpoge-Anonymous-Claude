module

public import Proofs.Convex.ConvexDerivFilterEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs1909

theorem aux_le_lem_9604 {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  obtain ⟨h0, h1⟩ := hr
  have a := hg.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1.le⟩ h0 hm
  have b := hg.le_slope_of_hasDerivAt ⟨h0.le, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1 hm
  rw [slope_def_field, sub_zero, div_le_iff₀ h0] at a
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at b
  constructor <;> linarith

variable {P : Type} (G : AuxNs4435 P)

theorem aux_lem_4934 (a b q : P) : G.d q (G.aux_sym_3431 a b 0) = G.d q a := by
  have := (G.d_interpolate_eq a b 0 ⟨le_rfl, zero_le_one⟩).1
  linarith [G.aux_le_lem_7654 q a (G.aux_sym_3431 a b 0), G.aux_le_lem_7654 q (G.aux_sym_3431 a b 0) a,
    G.aux_sym_336 a (G.aux_sym_3431 a b 0)]

theorem aux_eq_lem_15800 (a b q : P) : G.d q (G.aux_sym_3431 a b 1) = G.d q b := by
  have := (G.d_interpolate_eq a b 1 ⟨zero_le_one, le_rfl⟩).2
  linarith [G.aux_le_lem_7654 q b (G.aux_sym_3431 a b 1), G.aux_le_lem_7654 q (G.aux_sym_3431 a b 1) b,
    G.aux_sym_336 b (G.aux_sym_3431 a b 1)]

theorem convex_lem_19 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aux_sym_3431 a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α t hα ht h => ?_⟩
  obtain rfl : α = 1 - t := by linarith
  have hz : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hα ht h
  have h₁ : G.d (G.aux_sym_3431 a b x) (G.aux_sym_3431 a b ((1 - t) * x + t * y)) =
      t * G.d (G.aux_sym_3431 a b x) (G.aux_sym_3431 a b y) := by
    rw [G.aux_eq_lem_8821 a b hx hz, G.aux_eq_lem_8821 a b hx hy,
      show x - ((1 - t) * x + t * y) = t * (x - y) by ring, abs_mul, abs_of_nonneg ht,
      mul_assoc]
  have h₂ : G.d (G.aux_sym_3431 a b ((1 - t) * x + t * y)) (G.aux_sym_3431 a b y) =
      (1 - t) * G.d (G.aux_sym_3431 a b x) (G.aux_sym_3431 a b y) := by
    rw [G.aux_eq_lem_8821 a b hz hy, G.aux_eq_lem_8821 a b hx hy,
      show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring, abs_mul,
      abs_of_nonneg hα, mul_assoc]
  have h := G.aux_decl_458 ⟨ht, by linarith⟩ h₁ h₂ q
  rw [G.aux_eq_lem_8821 a b hx hy, mul_pow, sq_abs, G.aux_sym_336 _ q, G.aux_sym_336 _ q, G.aux_sym_336 _ q] at h
  simp only [smul_eq_mul]
  nlinarith [h]

theorem le_of_deriv_lem_2 (a b q : P) {r k : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r) :
    G.d q (G.aux_sym_3431 a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.aux_sym_3431 a b r) * k) * (r * G.d a b) ≤
      G.d q a ^ 2 ∧
    G.d q (G.aux_sym_3431 a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 -
        2 * (G.d q (G.aux_sym_3431 a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  have hm := (hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2)
  obtain ⟨h0, h1⟩ := aux_le_lem_9604 (convex_lem_19 G a b q) hr hm
  simp only [aux_lem_4934, aux_eq_lem_15800] at h0 h1
  norm_num at h0 h1
  constructor <;> nlinarith [h0, h1]

theorem aux_lem_32321 {a b q : P} {r : ℝ} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.aux_sym_3431 a b s)) r) :
    ∃ k, HasDerivAt (fun s => G.d q (G.aux_sym_3431 a b s)) (-k * G.d a b) r :=
  ⟨-deriv (fun s => G.d q (G.aux_sym_3431 a b s)) r / G.d a b, by
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩

theorem aux_lem_13343 {k : ℝ} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k :=
  ⟨Real.arccos k, ⟨Real.arccos_pos.2 (abs_lt.1 hk).2, Real.arccos_lt_pi.2 (abs_lt.1 hk).1⟩,
    Real.cos_arccos (abs_lt.1 hk).1.le (abs_lt.1 hk).2.le⟩

end aux_sym_4249.AuxNs1909
