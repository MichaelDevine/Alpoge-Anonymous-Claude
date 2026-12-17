module

public import Proofs.General.AuxModule46

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs811
open aux_sym_10020 AuxNs355
section Space
variable {X : Type} [MetricSpace X] [AuxNs355 X]
theorem mem_of_dist_lem {D L : Set X} (hC : AuxNs2133 (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := aux_lem_5750 hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, h_step_27721⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', h_step_41342, h_step_47577, hle⟩ := h y h_step_27721
  refine ⟨y', h_step_47577, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure h_step_41342), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
theorem dist_eq_of_nnreal_lem_12 {K : Set X} (h : AuxNs2133 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = aux_sym_2804 z ^ 2 - aux_sym_2804 (proj K z) ^ 2 := by
  linarith [dist_lem z (proj K z), (le_of_nnreal_lem_60 h hs z).1]
theorem aux_mem_lem_2314 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem list_sum_eq_lem_13 {K : Set X} (h : AuxNs938 K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → aux_sym_6129 z (l.foldr (· ⊞₂ ·) 0) = (l.map (aux_sym_6129 z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (aux_mem_lem_2314 h.zero h.box ht) _ hz,
      list_sum_eq_lem_13 h hz ht, List.map_cons, List.sum_cons]
theorem eq_of_list_lem_19 {K : Set X} (h : AuxNs938 K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, aux_sym_6129 z a = aux_sym_6129 z b := fun z hz => by
    rw [list_sum_eq_lem_13 h hz hl, list_sum_eq_lem_13 h hz hl', (e.map _).sum_eq]
  have ha := hs a (aux_mem_lem_2314 h.zero h.box hl); have hb := hs b (aux_mem_lem_2314 h.zero h.box hl')
  simp only [aux_sym_6129, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def AuxNs2807 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, AuxNs2133 K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem AuxNs2807.aux_le_lem_87 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ dist_eq_of_nnreal_lem_12 hK hs (x i)
  nlinarith [hr i, sq_nonneg (aux_sym_2804 p), dist_nonneg (x := x i) (y := p), aux_sym_6881 (x i)]
theorem AuxNs2807.aux_sym_181 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (n : ℕ) :
    dist (auxDef_12919 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_le_lem_186 n (fun i _ => h.aux_le_lem_87 hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (aux_lem_5750 hK (x (i + 1))).2 _
    (aux_mem_lem_418 (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev finsetDef_167 (N : ℕ) (y : ℕ → X) : X :=
  finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem AuxNs2807.aux_lem_16798 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (aux_sym_6643 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (aux_sym_3055 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    aux_sym_6129 (x i) (finsetDef_167 N x) ≤ aux_sym_6129 p (finsetDef_167 N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := aux_mem_lem_805 _ _ (Function.update x i p) aux_sym_6643 aux_sym_3055 hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using aux_sym_5184 hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := dist_sum_le_lem_31 _ _ x aux_sym_6643 aux_sym_3055 (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (le_of_nnreal_lem_60 hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.aux_le_lem_87 hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.aux_le_lem_87 hr i)
    (by positivity))) dist_nonneg ((aux_sym_6881 _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [dist_le_lem_38 (x i) p (finsetDef_167 N x) (finsetDef_167 N (Function.update x i p))]
theorem AuxNs2807.dist_finset_le_lem (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) (N : ℕ) :
    dist (finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have aux_sym_6643 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have aux_sym_3055 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := sum_le_of_finset_lem_20 _ _ x aux_sym_6643 aux_sym_3055
  set β := finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, aux_sym_3055, one_mul]
  have up : aux_sym_2804 β ^ 2 ≤ aux_sym_6129 p β + r ^ 2 / (N + 1) := hb ▸ avg (aux_sym_6129 p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.aux_lem_16798 hr N (by simp at hi; omega) aux_sym_6643 aux_sym_3055) (aux_sym_6643 i hi)
  have down : aux_sym_2804 p ^ 2 ≤ aux_sym_6129 β p := le_trans (le_of_eq (avg (aux_sym_2804 p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (le_of_nnreal_lem_60 hK hs (x i)).1])) (lo p)
  have aux_sym_4352 : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [dist_lem, aux_sym_876 p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem AuxNs2807.tendsto_nhds_lem_15 (h : AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) :
    Tendsto (fun N : ℕ => finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.dist_finset_le_lem hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end aux_sym_4249.aux_sym_1256.AuxNs811
