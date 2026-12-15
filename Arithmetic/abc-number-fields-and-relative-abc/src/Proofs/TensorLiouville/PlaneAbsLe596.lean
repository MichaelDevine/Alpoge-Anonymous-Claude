module

public import Proofs.ConvexMeasure.PlaneConvexMeasureLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.Plane

private theorem abs_le_lem_596 {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512) (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem abs_le_lem_1438 {u r δ : ℝ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  have h1 : |r * (u - 16)| ≤ δ := by
    rw [abs_mul, abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hu
  rw [abs_le] at h1 hr' ⊢
  constructor <;> linarith [h1.1, h1.2, hr'.1, hr'.2]

private theorem tensor_liouville_le_lem_108 {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l) (hα : 8 - 2 * δ ≤ α)
    (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  have h1 : (8 - 3 * δ) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
  have h2 : (8 - 2 * δ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) hα 2
  have h3 : X * α ≤ 40 * δ := by nlinarith [sq_nonneg δ]
  refine le_of_mul_le_mul_right (a := α) (h3.trans ?_) (by linarith)
  nlinarith

theorem euclid_sqrt_abs_le_lem (x y x' y' : ℝ) : dist (!₂[x, y] : EuclideanPlaneR2) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  linarith

private theorem tensor_liouville_le_of_abs_lem_4 {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (h_ne_zero_hyp_608 : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) : dist (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlaneR2) !₂[0, 8] ≤ 17 * δ := by
  have hs := (Real.sin_pos_of_mem_Ioo hθ).le
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    have hc := abs_nonneg (Real.cos θ)
    refine (one_le_sq_iff₀ (add_nonneg hc hs)).1 ?_
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), mul_nonneg hc hs]
  have h2 := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_608.le
  have h3 := mul_le_mul_of_nonneg_left (Real.sin_le_one θ) h_ne_zero_hyp_608.le
  have h4 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_mul, abs_of_pos h_ne_zero_hyp_608] at hX
    rw [abs_le] at hl ⊢
    constructor <;> linarith [hl.1, hl.2]
  rw [show (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlaneR2) = !₂[l * Real.cos θ, l * Real.sin θ] by
    ext i; fin_cases i <;> simp]
  refine (euclid_sqrt_abs_le_lem ..).trans ?_
  rw [sub_zero]
  linarith

variable {P : Type} (G : ConvexMeasureNs1390 P)

private theorem tensor_liouville_le_lem_268 {a b q : P} {r δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.polynomial_rings_eq_lem_2166 a b r) ≤ 8 + 2 * δ := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have h := G.combinatoricsGraphDef_36 hr' (G.prop_fld_1826 a b r hr').1 (G.prop_fld_1826 a b r hr').2 q
  rw [G.log_card_ne_zero_lem _ q, G.log_card_ne_zero_lem a q, G.log_card_ne_zero_lem b q] at h
  have h1 := mul_le_mul hα hβ (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_pos.2 hr.2).le
  have h3 := mul_le_mul_of_nonneg_left hb hr.1.le
  exact le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith) (by linarith))

theorem has_deriv_exists_lem_2 (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.polynomial_rings_eq_lem_2166 a b r) ∧
      HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → EuclideanPlaneR2) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlaneR2) i) ≤ 17 * δ := by
  have h_step_hyp_34564 := G.convexMeasureDef_116 a q b q'
  rw [G.log_card_ne_zero_lem a q, G.log_card_ne_zero_lem b q'] at h_step_hyp_34564
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := abs_le_lem_596 hδ.le (by linarith) hs
  have hab : 0 < G.d a b := by linarith [(abs_le.1 hu).1]
  obtain ⟨r, hr, hd⟩ := G.diff_exists_lem_6 a b q (r₀ := 1 / 2) (r₁ := 1 / 2 + δ / 16) (by norm_num)
    (by linarith) (by linarith)
  have h_mem_hyp_1344 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα := abs_le_lem_1438 hu h_mem_hyp_1344 (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hβ := abs_le_lem_1438 (r := 1 - r) hu ⟨by linarith [h_mem_hyp_1344.2], by linarith [h_mem_hyp_1344.1]⟩
    (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hα' : 8 - 2 * δ ≤ r * G.d a b := by linarith [(abs_le.1 hα).1]
  have hβ' : 8 - 2 * δ ≤ (1 - r) * G.d a b := by linarith [(abs_le.1 hβ).1]
  have mvpoly_poly_ideal_exists_lem_42 := tensor_liouville_le_lem_268 G hδ.le hδ1 h_mem_hyp_1344 ha hb hα' hβ'
  have h_eq_hyp_8056 := tensor_liouville_le_lem_268 G hδ.le hδ1 h_mem_hyp_1344 ha' hb' hα' hβ'
  have h_eq_hyp_6180 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b r) q'
  rw [G.log_card_ne_zero_lem (G.polynomial_rings_eq_lem_2166 a b r) q'] at h_eq_hyp_6180
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 8 - 3 * δ ≤ G.d q (G.polynomial_rings_eq_lem_2166 a b r) := by linarith [(abs_le.1 core_arithmetic_eq_lem_15176).1]
  have h_ne_zero_hyp_608 : 0 < G.d q (G.polynomial_rings_eq_lem_2166 a b r) := by linarith
  obtain ⟨k, hk⟩ := integral_le_of_convex_lem G hab hd
  obtain ⟨h1, h2⟩ := convex_measure_le_of_has_deriv_lem G a b q h_mem_hyp_1344 hk
  have hX : |G.d q (G.polynomial_rings_eq_lem_2166 a b r) * k| ≤ 7 * δ :=
    abs_le.2 ⟨neg_le.1 (tensor_liouville_le_lem_108 hδ.le hδ1 polynomial_rings_le_of_mvpoly_poly_lem_152 hβ' (by linarith)), tensor_liouville_le_lem_108 hδ.le hδ1 polynomial_rings_le_of_mvpoly_poly_lem_152 hα' (by linarith)⟩
  have schemes_curves_mem_lem_272 : |k| < 1 := by
    rw [abs_mul, abs_of_pos h_ne_zero_hyp_608] at hX
    exact lt_of_mul_lt_mul_left (by linarith) h_ne_zero_hyp_608.le
  obtain ⟨θ, hθ, rfl⟩ := convex_measure_le_lem_1712 schemes_curves_mem_lem_272
  refine ⟨r, h_mem_hyp_1344, θ, hθ, hab, h_ne_zero_hyp_608, hk, fun i => ?_⟩
  fin_cases i
  · refine (euclid_sqrt_abs_le_lem ..).trans ?_
    rw [sub_zero, abs_zero, ← abs_neg, show -(-(r * G.d a b) - -8) = r * G.d a b - 8 by ring]
    linarith
  · refine (euclid_sqrt_abs_le_lem ..).trans ?_
    rw [sub_zero, abs_zero]
    linarith
  · exact tensor_liouville_le_of_abs_lem_4 hθ h_ne_zero_hyp_608 (abs_le.2 ⟨by linarith, by linarith⟩) hX

theorem sum_le_lem_1308 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (val_fld_1682 : ∑ i, l i = 1) {A B : ι → EuclideanPlaneR2}
    {η : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) : dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le ..).trans ?_
  calc ∑ i, dist (l i • A i) (l i • B i) ≤ ∑ i, l i * η := sum_le_sum fun i _ => by
        rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
        exact mul_le_mul_of_nonneg_left (h i) (hl i)
    _ = η := by rw [← sum_mul, val_fld_1682, one_mul]

theorem abelian_heights_le_lem_270 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (val_fld_1682 : ∑ i, l i = 1) {A B : ι → EuclideanPlaneR2}
    {η R : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have key : ∀ i, x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2 ≤ 4 * R * η := fun i => by
    have h1 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
    have h2 := sum_le_lem_1308 hl val_fld_1682 h
    rw [dist_comm] at h2
    have h3 := pow_le_pow_left₀ (hx0 i) (hx i) 2
    have h4 : dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i) ≤ 2 * η := by linarith [h i]
    have h5 := mul_le_mul_of_nonneg_left h4 (dist_nonneg (x := ∑ j, l j • B j) (y := B i))
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right (hR i) (dist_nonneg.trans (h i))
    nlinarith [sq_nonneg (dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i))]
  calc _ ≤ ∑ i, l i * (4 * R * η) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hl i)
    _ = _ := by rw [← sum_mul, val_fld_1682, one_mul]

theorem sum_le_lem_562 (p : EuclideanPlaneR2) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlaneR2) j = p + !₂[0, 3] := by
  have h0 := abs_le.1 ((PiLp.norm_apply_le p 0).trans hp)
  have h1 := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · simp [Fin.sum_univ_three]; ring
  · ext i
    fin_cases i
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]

end PlacedTensorLiouville.Plane
