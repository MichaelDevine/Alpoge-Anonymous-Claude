module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
open CoreArithmeticNs3666 CoreArithmeticNs176
section Space
variable {X : Type} [MetricSpace X] [CoreArithmeticNs176 X]
theorem core_arithmetic_mem_of_closed_lem {D L : Set X} (hC : ConvexMeasureNs650 (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := abelian_heights_mem_of_submodule_lem hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, h_mem_hyp_2138⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', h_step_hyp_46788, h_step_hyp_53756, hle⟩ := h y h_mem_hyp_2138
  refine ⟨y', h_step_hyp_53756, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure h_step_hyp_46788), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]
theorem core_arithmetic_eq_lem_18992 {K : Set X} (h : ConvexMeasureNs650 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 - norm_integral_eq_of_measurable_lem (proj K z) ^ 2 := by
  linarith [abs_le_lem_16 z (proj K z), (core_arithmetic_le_lem_2206 h hs z).1]
theorem core_arithmetic_mem_lem_1108 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem convex_measure_eq_lem_7604 {K : Set X} (h : CoreArithmeticNs488 K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → tensorLiouvilleDef_126 z (l.foldr (· ⊞₂ ·) 0) = (l.map (tensorLiouvilleDef_126 z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (core_arithmetic_mem_lem_1108 h.zero h.box ht) _ hz,
      convex_measure_eq_lem_7604 h hz ht, List.map_cons, List.sum_cons]
theorem core_arithmetic_eq_lem_2768 {K : Set X} (h : CoreArithmeticNs488 K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, tensorLiouvilleDef_126 z a = tensorLiouvilleDef_126 z b := fun z hz => by
    rw [convex_measure_eq_lem_7604 h hz hl, convex_measure_eq_lem_7604 h hz hl', (e.map _).sum_eq]
  have ha := hs a (core_arithmetic_mem_lem_1108 h.zero h.box hl); have hb := hs b (core_arithmetic_mem_lem_1108 h.zero h.box hl')
  simp only [tensorLiouvilleDef_126, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def CoreArithmeticNs1634 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, ConvexMeasureNs650 K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem CoreArithmeticNs1634.integral_le_lem (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ core_arithmetic_eq_lem_18992 hK hs (x i)
  nlinarith [hr i, sq_nonneg (norm_integral_eq_of_measurable_lem p), dist_nonneg (x := x i) (y := p), convex_measure_eq_zero_lem_728 (x i)]
theorem CoreArithmeticNs1634.integrable_integral_eq_of_tendsto_lem (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (n : ℕ) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine convex_measure_le_lem_2090 n (fun i _ => h.integral_le_lem hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (abelian_heights_mem_of_submodule_lem hK (x (i + 1))).2 _
    (convex_measure_mem_lem_100 (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev IsSumLePred26 (N : ℕ) (y : ℕ → X) : X :=
  convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem CoreArithmeticNs1634.core_arithmetic_ne_zero_lem_404 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (polynomial_rings_lt_lem_158 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (abelianHeightsDef_260 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    tensorLiouvilleDef_126 (x i) (IsSumLePred26 N x) ≤ tensorLiouvilleDef_126 p (IsSumLePred26 N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := core_arithmetic_mem_lem_402 _ _ (Function.update x i p) polynomial_rings_lt_lem_158 abelianHeightsDef_260 hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using abelian_heights_mem_of_submodule_lem_2 hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := sum_le_lem_1280 _ _ x polynomial_rings_lt_lem_158 abelianHeightsDef_260 (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (core_arithmetic_le_lem_2206 hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.integral_le_lem hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.integral_le_lem hr i)
    (by positivity))) dist_nonneg ((convex_measure_eq_zero_lem_728 _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [convex_measure_le_lem_486 (x i) p (IsSumLePred26 N x) (IsSumLePred26 N (Function.update x i p))]
theorem CoreArithmeticNs1634.core_arithmetic_le_lem_254 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (N : ℕ) :
    dist (convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have polynomial_rings_lt_lem_158 : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have abelianHeightsDef_260 : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := sum_le_lem_246 _ _ x polynomial_rings_lt_lem_158 abelianHeightsDef_260
  set β := convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, abelianHeightsDef_260, one_mul]
  have up : norm_integral_eq_of_measurable_lem β ^ 2 ≤ tensorLiouvilleDef_126 p β + r ^ 2 / (N + 1) := hb ▸ avg (tensorLiouvilleDef_126 p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.core_arithmetic_ne_zero_lem_404 hr N (by simp at hi; omega) polynomial_rings_lt_lem_158 abelianHeightsDef_260) (polynomial_rings_lt_lem_158 i hi)
  have down : norm_integral_eq_of_measurable_lem p ^ 2 ≤ tensorLiouvilleDef_126 β p := le_trans (le_of_eq (avg (norm_integral_eq_of_measurable_lem p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (core_arithmetic_le_lem_2206 hK hs (x i)).1])) (lo p)
  have norm_le_lem_480 : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [abs_le_lem_16, convex_measure_eq_lem_500 p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem CoreArithmeticNs1634.tendsto_eq_lem_20 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) :
    Tendsto (fun N : ℕ => convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.core_arithmetic_le_lem_254 hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
