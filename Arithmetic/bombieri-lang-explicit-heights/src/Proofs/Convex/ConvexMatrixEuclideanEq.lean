module

public import Proofs.Convex.ConvexMeasureDerivEq

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type}

theorem dist_eq_lem_99 (p q : AuxNs119) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_lem_16 (p q z : AuxNs119) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_eq_lem_99, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_eq_lem_68 (s t : ℝ) : dist (!₂[s, 0] : AuxNs119) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_eq_lem_99]

theorem dist_eq_lem_4 (p q : AuxNs119) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_lem_16, dist_self, dist_comm q p]
  ring

theorem dist_eq_lem_3 (p q : AuxNs119) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_lem_16, dist_self]
  ring

def AuxNs3807 (F : AuxStruct18 P) (γ : ℝ → P) (x : P) (X : AuxNs119) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem of_dist_lem_3 (F : AuxStruct18 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : AuxNs119}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    AuxNs3807 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.aux_sym_1976 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have h_step_54295 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have aux_sym_7077 := F.aux_decl_458 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, h_step_54295]; ring)
    (by rw [hγ, hγ, h_step_54295, show s - (2 * s - t) = t - s by ring]; ring) x
  have h_step_19063 := hle (2 * s - t)
  rw [F.aux_sym_336 (γ s), F.aux_sym_336 (γ t), F.aux_sym_336 (γ _) x, hs, hγ, sq_abs] at aux_sym_7077
  simp only [dist_eq_lem_99, Matrix.cons_val_zero, Matrix.cons_val_one] at aux_sym_7077 h_step_19063 ⊢
  linarith

variable (G : AuxNs4435 P) {γ : ℝ → P}

theorem AuxNs3807.aux_sym_3431 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119} (hq : AuxNs3807 G.toAuxStruct18 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs3807 G.toAuxStruct18 γ (G.aux_sym_3431 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine of_dist_lem_3 _ hγ (fun t => ?_) s ?_
  · have := aux_le_lem_3701 G (γ s) q hl (γ t)
    rwa [hγ, hq, G.aux_sym_336 (γ s) q, hq, ← dist_eq_lem_68, dist_comm Q !₂[s, 0], ← dist_lem_16] at this
  · rw [G.aux_sym_336, aux_eq_lem_1807 G _ _ hl, G.aux_sym_336, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_eq_lem_4 _ _ hl.1]

theorem AuxNs3807.dist_eq_lem_129 {F : AuxStruct18 P} {x y : P} {X Y : AuxNs119} (hx : AuxNs3807 F γ x X) (hy : AuxNs3807 F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [aux_eq_lem_9946 F hz, F.aux_sym_336, hy, ← hX, dist_comm]

theorem AuxNs3807.aux_le_lem_87 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : AuxNs119} (hx : AuxNs3807 G.toAuxStruct18 γ x X)
    (hy : AuxNs3807 G.toAuxStruct18 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.dist_eq_lem_129 hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.aux_sym_336]; exact (hy.dist_eq_lem_129 hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have h_step_9400 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : AuxNs119) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := aux_le_lem_3701 G x (γ u) hσ1 (G.aux_sym_3431 y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (aux_le_lem_3701 G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (aux_le_lem_3701 G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.aux_sym_336 x (G.aux_sym_3431 ..), G.aux_sym_336 (γ u), hx] at c0
  rw [G.aux_sym_336 (γ 0), hx, hy, G.aux_sym_336 y x] at c1
  rw [hy, hy, hγ, ← dist_eq_lem_68] at c2
  have e0 := dist_lem_16 X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : AuxNs119)) σ
  rw [h_step_9400, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_lem_16, dist_lem_16, dist_comm Y X, dist_comm _ X] at e0
  have h_step_45035 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.aux_sym_3431 x (γ u) σ) (G.aux_sym_3431 y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right h_step_45035 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.aux_sym_1976 ..) two_ne_zero).1 hsq

theorem dist_lem_7 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119} (hQ : 0 ≤ Q 1)
    (hq : AuxNs3807 G.toAuxStruct18 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 (γ s) q l) (G.aux_sym_3431 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : AuxNs119) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.aux_sym_3431 G hγ s hl
  have h2 := hq.aux_sym_3431 G hγ t hm
  refine le_antisymm (aux_le_lem_798 _ dist_nonneg ?_)
    (h1.aux_le_lem_87 G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have aux_sym_7077 := aux_le_lem_3701 G (γ s) q hl (G.aux_sym_3431 (γ t) q m)
  rw [G.aux_sym_336 (γ s), h2, G.aux_sym_336 q, aux_eq_lem_10724 G _ _ hm, G.aux_sym_336 (γ t), G.aux_sym_336 (γ s), hq, hq] at aux_sym_7077
  rw [dist_lem_16, dist_comm Q, dist_eq_lem_3 _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact aux_sym_7077

theorem aux_lem_21957 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119} (hQ : 0 < Q 1)
    (hq : AuxNs3807 G.toAuxStruct18 γ q Q) : ∃ f : AuxNs119 → P,
      (∀ p ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.aux_sym_3431 (γ s) q l := by
  refine ⟨fun w => G.aux_sym_3431 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : AuxNs119, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [dist_lem_7 G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : AuxNs119) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : AuxNs119) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem sum_lem_7 {ι : Type} [Fintype ι] (F : AuxStruct18 P) (f : AuxNs119 → P) (H : Set AuxNs119) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → AuxNs119) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (aux_sym_2961 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v aux_sym_6589 α β hα hβ hsum => ?_⟩
    have hm := hH hu aux_sym_6589 hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have h_step_10953 : β ≤ 1 := by linarith
    have aux_sym_7077 := F.aux_decl_458 (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, h_step_10953⟩
      (by rw [hf _ hu _ hm, hf _ hu _ aux_sym_6589, dist_eq_lem_4 _ _ hβ])
      (by rw [hf _ hm _ aux_sym_6589, hf _ hu _ aux_sym_6589, dist_eq_lem_3 _ _ h_step_10953]) p
    rw [hf _ hu _ aux_sym_6589] at aux_sym_7077
    simp only [smul_eq_mul, dist_lem_16]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) aux_sym_2961 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.aux_sym_336 p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end AuxNs4797

end aux_sym_4249
