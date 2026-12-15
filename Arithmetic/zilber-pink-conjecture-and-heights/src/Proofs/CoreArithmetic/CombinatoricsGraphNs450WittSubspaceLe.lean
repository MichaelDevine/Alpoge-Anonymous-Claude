module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2

@[expose] public section

open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs450

theorem witt_subspace_le_lem_1166 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [CoreArithmeticNs176 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CoreArithmeticNs176.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CoreArithmeticNs176.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (CoreArithmeticNs176.convex_measure_le_lem_1080 _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem sum_le_lem_632 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [CoreArithmeticNs176 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CoreArithmeticNs176.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CoreArithmeticNs176.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := witt_subspace_le_lem_1166 hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [ConvexMeasureNs1358 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : ConvexMeasureNs994 X ι Γ)

theorem sum_eq_lem_110 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (matrix_linear_eq_zero_lem_1342 : Pairwise fun k l => tensorLiouvilleDef_126 (c.comb (b k)) (c.comb (b l)) = 0) :
    norm_integral_eq_of_measurable_lem (c.comb (∑ k, b k)) ^ 2 = ∑ k, norm_integral_eq_of_measurable_lem (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, hs, c.sum_eq_lem_568]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_500, c.sum_eq_lem_568, Fintype.sum_eq_single k fun l hl => by rw [matrix_linear_eq_zero_lem_1342 hl, mul_zero],
    ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
  simp

theorem sum_le_lem_1378 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, norm_integral_eq_of_measurable_lem (c.comb (b l)) ≤ N)
    (matrix_linear_eq_zero_lem_1342 : Pairwise fun k l => tensorLiouvilleDef_126 (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.combinatorics_graph_eq_lem_6112]
  refine (ConvexMeasureNs1358.convex_measure_le_lem_4016 _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.convex_measure_eq_of_zmod_lem_578, ConvexMeasureNs1358.convex_measure_eq_lem_6884, mul_pow, sum_eq_lem_110 c b matrix_linear_eq_zero_lem_1342]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs450
