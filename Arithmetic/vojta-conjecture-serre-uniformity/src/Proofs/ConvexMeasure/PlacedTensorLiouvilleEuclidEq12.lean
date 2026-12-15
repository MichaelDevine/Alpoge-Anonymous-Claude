module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart45

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type}

theorem euclid_eq_lem_12 (p q : EuclideanPlaneR2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem convex_measure_eq_lem_6274 (p q z : EuclideanPlaneR2) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [euclid_eq_lem_12, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem abs_le_lem_1130 (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlaneR2) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [euclid_eq_lem_12]

theorem convex_measure_le_lem_48 (p q : EuclideanPlaneR2) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, convex_measure_eq_lem_6274, dist_self, dist_comm q p]
  ring

theorem convex_measure_eq_lem_96 (p q : EuclideanPlaneR2) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [convex_measure_eq_lem_6274, dist_self]
  ring

def ConvexMeasureNs1208 (F : LogPlacedTensorCost P) (γ : ℝ → P) (x : P) (X : EuclideanPlaneR2) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem convex_measure_prop_of_abs_lem_6 (F : LogPlacedTensorCost P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlaneR2}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    ConvexMeasureNs1208 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.tensor_liouville_eq_zero_lem_14 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have h_norm_le_hyp_172 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have core_arithmetic_mem_lem_832 := F.combinatoricsGraphDef_36 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, h_norm_le_hyp_172]; ring)
    (by rw [hγ, hγ, h_norm_le_hyp_172, show s - (2 * s - t) = t - s by ring]; ring) x
  have h_eq_hyp_3362 := hle (2 * s - t)
  rw [F.log_card_ne_zero_lem (γ s), F.log_card_ne_zero_lem (γ t), F.log_card_ne_zero_lem (γ _) x, hs, hγ, sq_abs] at core_arithmetic_mem_lem_832
  simp only [euclid_eq_lem_12, Matrix.cons_val_zero, Matrix.cons_val_one] at core_arithmetic_mem_lem_832 h_eq_hyp_3362 ⊢
  linarith

variable (G : ConvexMeasureNs1390 P) {γ : ℝ → P}

theorem ConvexMeasureNs1208.polynomial_rings_eq_lem_2166 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2} (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs1208 G.toLogPlacedTensorCost γ (G.polynomial_rings_eq_lem_2166 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine convex_measure_prop_of_abs_lem_6 _ hγ (fun t => ?_) s ?_
  · have := convex_measure_le_lem_1500 G (γ s) q hl (γ t)
    rwa [hγ, hq, G.log_card_ne_zero_lem (γ s) q, hq, ← abs_le_lem_1130, dist_comm Q !₂[s, 0], ← convex_measure_eq_lem_6274] at this
  · rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G _ _ hl, G.log_card_ne_zero_lem, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      convex_measure_le_lem_48 _ _ hl.1]

theorem ConvexMeasureNs1208.convex_measure_eq_lem_6396 {F : LogPlacedTensorCost P} {x y : P} {X Y : EuclideanPlaneR2} (hx : ConvexMeasureNs1208 F γ x X) (hy : ConvexMeasureNs1208 F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [convex_measure_eq_lem_4470 F hz, F.log_card_ne_zero_lem, hy, ← hX, dist_comm]

theorem ConvexMeasureNs1208.integral_le_lem (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlaneR2} (hx : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ x X)
    (hy : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.convex_measure_eq_lem_6396 hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.log_card_ne_zero_lem]; exact (hy.convex_measure_eq_lem_6396 hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have h_step_hyp_10702 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlaneR2) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := convex_measure_le_lem_1500 G x (γ u) hσ1 (G.polynomial_rings_eq_lem_2166 y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1500 G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (convex_measure_le_lem_1500 G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.log_card_ne_zero_lem x (G.polynomial_rings_eq_lem_2166 ..), G.log_card_ne_zero_lem (γ u), hx] at c0
  rw [G.log_card_ne_zero_lem (γ 0), hx, hy, G.log_card_ne_zero_lem y x] at c1
  rw [hy, hy, hγ, ← abs_le_lem_1130] at c2
  have e0 := convex_measure_eq_lem_6274 X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlaneR2)) σ
  rw [h_step_hyp_10702, dist_self, dist_comm X, dist_comm !₂[u, 0], convex_measure_eq_lem_6274, convex_measure_eq_lem_6274, dist_comm Y X, dist_comm _ X] at e0
  have h_step_hyp_50860 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 x (γ u) σ) (G.polynomial_rings_eq_lem_2166 y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right h_step_hyp_50860 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.tensor_liouville_eq_zero_lem_14 ..) two_ne_zero).1 hsq

theorem convex_measure_eq_of_abs_lem_4 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2} (hQ : 0 ≤ Q 1)
    (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 (γ s) q l) (G.polynomial_rings_eq_lem_2166 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlaneR2) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.polynomial_rings_eq_lem_2166 G hγ s hl
  have h2 := hq.polynomial_rings_eq_lem_2166 G hγ t hm
  refine le_antisymm (convex_measure_le_lem_342 _ dist_nonneg ?_)
    (h1.integral_le_lem G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_1500 G (γ s) q hl (G.polynomial_rings_eq_lem_2166 (γ t) q m)
  rw [G.log_card_ne_zero_lem (γ s), h2, G.log_card_ne_zero_lem q, convex_measure_eq_zero_lem_756 G _ _ hm, G.log_card_ne_zero_lem (γ t), G.log_card_ne_zero_lem (γ s), hq, hq] at core_arithmetic_mem_lem_832
  rw [convex_measure_eq_lem_6274, dist_comm Q, convex_measure_eq_lem_96 _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact core_arithmetic_mem_lem_832

theorem abs_lt_of_diff_on_diff_lem_8 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2} (hQ : 0 < Q 1)
    (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) : ∃ f : EuclideanPlaneR2 → P,
      (∀ p ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.polynomial_rings_eq_lem_2166 (γ s) q l := by
  refine ⟨fun w => G.polynomial_rings_eq_lem_2166 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : EuclideanPlaneR2, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [convex_measure_eq_of_abs_lem_4 G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlaneR2) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlaneR2) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem sum_le_of_convex_lem {ι : Type} [Fintype ι] (F : LogPlacedTensorCost P) (f : EuclideanPlaneR2 → P) (H : Set EuclideanPlaneR2) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlaneR2) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (val_fld_1682 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v core_arithmetic_eq_lem_15176 α β hα hβ hsum => ?_⟩
    have hm := hH hu core_arithmetic_eq_lem_15176 hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have h_le_hyp_2972 : β ≤ 1 := by linarith
    have core_arithmetic_mem_lem_832 := F.combinatoricsGraphDef_36 (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, h_le_hyp_2972⟩
      (by rw [hf _ hu _ hm, hf _ hu _ core_arithmetic_eq_lem_15176, convex_measure_le_lem_48 _ _ hβ])
      (by rw [hf _ hm _ core_arithmetic_eq_lem_15176, hf _ hu _ core_arithmetic_eq_lem_15176, convex_measure_eq_lem_96 _ _ h_le_hyp_2972]) p
    rw [hf _ hu _ core_arithmetic_eq_lem_15176] at core_arithmetic_mem_lem_832
    simp only [smul_eq_mul, convex_measure_eq_lem_6274]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) val_fld_1682 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.log_card_ne_zero_lem p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end ConvexMeasureNs1534

end PlacedTensorLiouville
