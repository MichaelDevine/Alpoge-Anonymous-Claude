module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart90

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type}

theorem euclid_eq_lem_12 (p q : EuclideanPlaneR2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem convex_measure_eq_lem_6458 (X : EuclideanPlaneR2) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [euclid_eq_lem_12]

theorem convex_measure_eq_lem_6274 (p q z : EuclideanPlaneR2) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [euclid_eq_lem_12, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem abs_le_lem_1130 (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlaneR2) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem convex_measure_le_lem_48 (p q : EuclideanPlaneR2) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem convex_measure_eq_lem_96 (p q : EuclideanPlaneR2) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def ConvexMeasureNs1208 (F : LogPlacedTensorCost P) (γ : ℝ → P) (x : P) (X : EuclideanPlaneR2) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem convex_measure_prop_of_abs_lem_6 (F : LogPlacedTensorCost P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlaneR2}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    ConvexMeasureNs1208 F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.combinatoricsGraphDef_36 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.log_card_ne_zero_lem _ x, F.log_card_ne_zero_lem _ x, F.log_card_ne_zero_lem _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.tensor_liouville_eq_zero_lem_14 _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [convex_measure_eq_lem_6458] at *
  nlinarith

variable (G : ConvexMeasureNs1390 P) {γ : ℝ → P}

theorem ConvexMeasureNs1208.polynomial_rings_eq_lem_2166 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2}
    (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs1208 G.toLogPlacedTensorCost γ (G.polynomial_rings_eq_lem_2166 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine convex_measure_prop_of_abs_lem_6 G.toLogPlacedTensorCost hγ (fun t => ?_) s ?_
  · have h := convex_measure_le_lem_1500 G (γ s) q hl (γ t)
    rw [hγ, G.log_card_ne_zero_lem (γ s) q, hq, hq] at h
    rw [convex_measure_eq_lem_6274, abs_le_lem_1130, dist_comm _ Q]; exact h
  · rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G _ _ hl, dist_comm, convex_measure_le_lem_48 _ _ hl.1, dist_comm, ← hq, G.log_card_ne_zero_lem]

theorem ConvexMeasureNs1208.convex_measure_eq_lem_6396 {F : LogPlacedTensorCost P} {x y : P} {X Y : EuclideanPlaneR2} (hx : ConvexMeasureNs1208 F γ x X) (hy : ConvexMeasureNs1208 F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [convex_measure_eq_lem_4470 F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.log_card_ne_zero_lem, hy, dist_comm, ← hX]

theorem ConvexMeasureNs1208.integral_le_lem (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlaneR2}
    (hx : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ x X)
    (hy : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | h_step_hyp_61424
  · exact (ConvexMeasureNs1208.convex_measure_eq_lem_6396 hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | h_mem_hyp_2608
  · rw [G.log_card_ne_zero_lem, dist_comm]; exact (ConvexMeasureNs1208.convex_measure_eq_lem_6396 hy hx h0.symm).ge
  obtain ⟨σ, h_le_hyp_11494, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h_le_hyp_11494.le, hσ1.le⟩
  have hw := ConvexMeasureNs1208.polynomial_rings_eq_lem_2166 G hγ hy 0 hσ
  set w := G.polynomial_rings_eq_lem_2166 (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := convex_measure_le_lem_1500 G x (γ u) hσ w
  have h2 := convex_measure_le_lem_1500 G (γ 0) y hσ x
  have e1 := convex_measure_eq_lem_6274 X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := convex_measure_eq_lem_6274 !₂[0, 0] Y X σ
  rw [G.log_card_ne_zero_lem (γ u), hw, hx] at h1
  rw [G.log_card_ne_zero_lem w, G.log_card_ne_zero_lem (γ 0) x, hx, G.log_card_ne_zero_lem y, G.log_card_ne_zero_lem (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have linear_recurrence_eq_lem_486 : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 x (γ u) σ) w)]
  have linear_recurrence_eq_lem_320 := (mul_nonneg_iff_of_pos_left (by linarith)).1 linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_844 : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left h_le_hyp_11494).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.tensor_liouville_eq_zero_lem_14 x y) two_ne_zero).1 (by linarith)

theorem convex_measure_eq_of_abs_lem_4 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2} (hQ : 0 ≤ Q 1)
    (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.polynomial_rings_eq_lem_2166 (γ s) q l) (G.polynomial_rings_eq_lem_2166 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlaneR2) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := ConvexMeasureNs1208.polynomial_rings_eq_lem_2166 G hγ hq s hl
  refine le_antisymm ?_ (ConvexMeasureNs1208.integral_le_lem G hγ ha (ConvexMeasureNs1208.polynomial_rings_eq_lem_2166 G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.log_card_ne_zero_lem]
  refine convex_measure_le_lem_342 _ dist_nonneg ?_
  have h := convex_measure_le_lem_1500 G (γ t) q hm (G.polynomial_rings_eq_lem_2166 (γ s) q l)
  rw [G.log_card_ne_zero_lem (γ t), ha, G.log_card_ne_zero_lem q, convex_measure_eq_zero_lem_756 G _ _ hl, G.log_card_ne_zero_lem (γ s), hq, G.log_card_ne_zero_lem (γ t),
    hq] at h
  rw [dist_comm, convex_measure_eq_lem_6274, dist_comm !₂[t, 0], dist_comm Q, convex_measure_eq_lem_96 _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem abs_lt_of_diff_on_diff_lem_8 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlaneR2} (hQ : 0 < Q 1)
    (hq : ConvexMeasureNs1208 G.toLogPlacedTensorCost γ q Q) : ∃ f : EuclideanPlaneR2 → P,
      (∀ p ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.polynomial_rings_eq_lem_2166 (γ s) q l := by
  have hl (w : EuclideanPlaneR2) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : EuclideanPlaneR2) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.polynomial_rings_eq_lem_2166 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨h_le_hyp_9426, h_step_hyp_40202⟩
    dsimp only
    rw [convex_measure_eq_of_abs_lem_4 G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' h_le_hyp_9426 h_step_hyp_40202), key p hp1, key p' h_step_hyp_40202]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlaneR2) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem sum_le_of_convex_lem {ι : Type} [Fintype ι] (F : LogPlacedTensorCost P) (f : EuclideanPlaneR2 → P) (H : Set EuclideanPlaneR2) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlaneR2) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (val_fld_1682 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.combinatoricsGraphDef_36 (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, convex_measure_le_lem_48 _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, convex_measure_eq_lem_96 _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := convex_measure_eq_lem_6274 a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) val_fld_1682 (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.log_card_ne_zero_lem p, dist_comm w]
  linarith

end ConvexMeasureNs1534

end PlacedTensorLiouville
