module

public import Proofs.Convex.ConvexMeasureDerivEq2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs4797
variable {P : Type}

theorem dist_eq_lem_99 (p q : AuxNs119) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_eq_lem_130 (X : AuxNs119) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [dist_eq_lem_99]

theorem dist_lem_16 (p q z : AuxNs119) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_eq_lem_99, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_eq_lem_68 (s t : ℝ) : dist (!₂[s, 0] : AuxNs119) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_eq_lem_4 (p q : AuxNs119) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem dist_eq_lem_3 (p q : AuxNs119) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def AuxNs3807 (F : AuxStruct18 P) (γ : ℝ → P) (x : P) (X : AuxNs119) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem of_dist_lem_3 (F : AuxStruct18 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : AuxNs119}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    AuxNs3807 F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.aux_decl_458 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.aux_sym_336 _ x, F.aux_sym_336 _ x, F.aux_sym_336 _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.aux_sym_1976 _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [dist_eq_lem_130] at *
  nlinarith

variable (G : AuxNs4435 P) {γ : ℝ → P}

theorem AuxNs3807.aux_sym_3431 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119}
    (hq : AuxNs3807 G.toAuxStruct18 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs3807 G.toAuxStruct18 γ (G.aux_sym_3431 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine of_dist_lem_3 G.toAuxStruct18 hγ (fun t => ?_) s ?_
  · have h := aux_le_lem_3701 G (γ s) q hl (γ t)
    rw [hγ, G.aux_sym_336 (γ s) q, hq, hq] at h
    rw [dist_lem_16, dist_eq_lem_68, dist_comm _ Q]; exact h
  · rw [G.aux_sym_336, aux_eq_lem_1807 G _ _ hl, dist_comm, dist_eq_lem_4 _ _ hl.1, dist_comm, ← hq, G.aux_sym_336]

theorem AuxNs3807.dist_eq_lem_129 {F : AuxStruct18 P} {x y : P} {X Y : AuxNs119} (hx : AuxNs3807 F γ x X) (hy : AuxNs3807 F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [aux_eq_lem_9946 F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.aux_sym_336, hy, dist_comm, ← hX]

theorem AuxNs3807.aux_le_lem_87 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : AuxNs119}
    (hx : AuxNs3807 G.toAuxStruct18 γ x X)
    (hy : AuxNs3807 G.toAuxStruct18 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | h_step_54353
  · exact (AuxNs3807.dist_eq_lem_129 hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | h_step_33655
  · rw [G.aux_sym_336, dist_comm]; exact (AuxNs3807.dist_eq_lem_129 hy hx h0.symm).ge
  obtain ⟨σ, h_step_41279, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h_step_41279.le, hσ1.le⟩
  have hw := AuxNs3807.aux_sym_3431 G hγ hy 0 hσ
  set w := G.aux_sym_3431 (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := aux_le_lem_3701 G x (γ u) hσ w
  have h2 := aux_le_lem_3701 G (γ 0) y hσ x
  have e1 := dist_lem_16 X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := dist_lem_16 !₂[0, 0] Y X σ
  rw [G.aux_sym_336 (γ u), hw, hx] at h1
  rw [G.aux_sym_336 w, G.aux_sym_336 (γ 0) x, hx, G.aux_sym_336 y, G.aux_sym_336 (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have aux_sym_5336 : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.aux_sym_3431 x (γ u) σ) w)]
  have aux_sym_3657 := (mul_nonneg_iff_of_pos_left (by linarith)).1 aux_sym_5336
  have aux_sym_9236 : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left h_step_41279).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.aux_sym_1976 x y) two_ne_zero).1 (by linarith)

theorem dist_lem_7 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119} (hQ : 0 ≤ Q 1)
    (hq : AuxNs3807 G.toAuxStruct18 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aux_sym_3431 (γ s) q l) (G.aux_sym_3431 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : AuxNs119) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := AuxNs3807.aux_sym_3431 G hγ hq s hl
  refine le_antisymm ?_ (AuxNs3807.aux_le_lem_87 G hγ ha (AuxNs3807.aux_sym_3431 G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.aux_sym_336]
  refine aux_le_lem_798 _ dist_nonneg ?_
  have h := aux_le_lem_3701 G (γ t) q hm (G.aux_sym_3431 (γ s) q l)
  rw [G.aux_sym_336 (γ t), ha, G.aux_sym_336 q, aux_eq_lem_10724 G _ _ hl, G.aux_sym_336 (γ s), hq, G.aux_sym_336 (γ t),
    hq] at h
  rw [dist_comm, dist_lem_16, dist_comm !₂[t, 0], dist_comm Q, dist_eq_lem_3 _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem aux_lem_21957 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : AuxNs119} (hQ : 0 < Q 1)
    (hq : AuxNs3807 G.toAuxStruct18 γ q Q) : ∃ f : AuxNs119 → P,
      (∀ p ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : AuxNs119 | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.aux_sym_3431 (γ s) q l := by
  have hl (w : AuxNs119) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : AuxNs119) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.aux_sym_3431 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨h_step_33565, h_step_35488⟩
    dsimp only
    rw [dist_lem_7 G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' h_step_33565 h_step_35488), key p hp1, key p' h_step_35488]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : AuxNs119) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem sum_lem_7 {ι : Type} [Fintype ι] (F : AuxStruct18 P) (f : AuxNs119 → P) (H : Set AuxNs119) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → AuxNs119) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (aux_sym_2961 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.aux_decl_458 (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, dist_eq_lem_4 _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, dist_eq_lem_3 _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := dist_lem_16 a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) aux_sym_2961 (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.aux_sym_336 p, dist_comm w]
  linarith

end AuxNs4797

end aux_sym_4249
