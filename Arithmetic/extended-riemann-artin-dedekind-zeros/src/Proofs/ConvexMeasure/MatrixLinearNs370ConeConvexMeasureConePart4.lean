module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y]
  [CoreArithmeticNs176 Y]
def ConvexMeasureConeNs8 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def ArtinGaloisStruct2 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (IsAbsPropPred60 x)
def absDef_120 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => absDef_120 x n ⊞₂ x n
theorem abs_eq_lem_1392 (x : ℕ → X) (n : ℕ) : absDef_120 x n = abs_eq_zero_lem_246 x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem sum_le_lem_308 (x : ℕ → X) (n : ℕ) :
    absDef_120 x (n + 1) = ((n : ℝ≥0) + 1) • IsAbsPropPred60 x n := by
  rw [abs_eq_lem_1392, sum_le_lem_972, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_le_lem_1212 (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 (x i) ξ ≤ tensorLiouvilleDef_126 (absDef_120 x n) ξ := by
  simpa only [convex_measure_eq_lem_500 ξ, abs_eq_lem_1392] using sum_le_lem_286 ξ x n
variable {x : ℕ → X}

private structure ConvexMeasureConeNs12 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [CoreArithmeticNs176 X] in
private theorem convex_measure_eq_zero_lem_794 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [CoreArithmeticNs176 X] in
theorem ConvexMeasureConeNs8.witt_subspace_eq_of_matrix_zmod_lem (h : ConvexMeasureConeNs8 x) (i : ℕ) : norm_integral_eq_of_measurable_lem (x i) = norm_integral_eq_of_measurable_lem (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [norm_integral_eq_of_measurable_lem, hx, convex_measure_eq_zero_lem_794 hs] using hf.dist_eq (x 0) 0
omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem convex_measure_eq_lem_2528 {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def IsPolynomialRingsExistsPred102 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; convexMeasureDef_750 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem card_sum_le_lem_136 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_3570 (h : ConvexMeasureConeNs8 x) {n i : ℕ} (hi : i ≤ n) :
    dist (IsPolynomialRingsExistsPred102 x n) (x i) = dist (IsPolynomialRingsExistsPred102 x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine convex_measure_eq_lem_2528 hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [IsPolynomialRingsExistsPred102, core_arithmetic_eq_lem_22438 _ _ _ w (card_sum_le_lem_136 n) hf]
  simp only [hx]
  exact core_arithmetic_eq_lem_22018 _ _ x w (card_sum_le_lem_136 n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem ConvexMeasureConeNs8.sum_le_lem_1276 (h : ConvexMeasureConeNs8 x) (n : ℕ) (y : X) :
    dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (IsPolynomialRingsExistsPred102 x n) (x i) ^ 2 ≤ _ :=
    sum_le_lem_1230 _ _ x (fun _ _ => by positivity) (card_sum_le_lem_136 n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.convex_measure_eq_lem_3570 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, card_sum_le_lem_136,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2566 (h : ConvexMeasureConeNs8 x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.sum_le_lem_1276 n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2020 (h : ConvexMeasureConeNs8 x) : CauchySeq (IsPolynomialRingsExistsPred102 x) := by
  have key : ∀ n m, n ≤ m →
      dist (IsPolynomialRingsExistsPred102 x m) (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤ dist (IsPolynomialRingsExistsPred102 x m) (x 0) ^ 2 :=
    fun n m hnm => h.convex_measure_le_lem_2566 n fun i hi => h.convex_measure_eq_lem_3570 (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2) :=
    ⟨norm_integral_eq_of_measurable_lem (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.convex_measure_le_lem_2566 n (y := 0) fun i _ => (dist_comm _ _).trans (h.witt_subspace_eq_of_matrix_zmod_lem i)
      nlinarith [sq_nonneg (dist 0 (IsPolynomialRingsExistsPred102 x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem ConvexMeasureConeNs8.polynomial_rings_exists_lem_780 (h : ConvexMeasureConeNs8 x) : ∃ p, ConvexMeasureConeNs12 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.convex_measure_le_lem_2020
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.convex_measure_eq_lem_3570 hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.sum_le_lem_1276 n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem ConvexMeasureConeNs12.convex_measure_eq_lem_2784 {p y : X} (hp : ConvexMeasureConeNs12 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem ConvexMeasureConeNs12.finrank_abs_zmod_ne_zero_lem {p : X} (hp : ConvexMeasureConeNs12 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.convex_measure_eq_lem_2784 (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem ConvexMeasureConeNs12.convex_measure_le_lem_3504 {p : X} (hp : ConvexMeasureConeNs12 x p) (h : ConvexMeasureConeNs8 x) (n : ℕ) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine convex_measure_le_lem_2090 n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (convex_measure_eq_lem_2528 hf hx ?_).le
  rw [convex_measure_eq_lem_5574 hf]
  exact dist_le_zero.1 (convex_measure_le_lem_264 (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem ConvexMeasureConeNs12.tendsto_prop_of_matrix_lem {p : X} (hp : ConvexMeasureConeNs12 x p) (h : ConvexMeasureConeNs8 x) :
    Tendsto (IsAbsPropPred60 x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.convex_measure_le_lem_3504 h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_1942 (h : ConvexMeasureConeNs8 x) : ConvexMeasureConeNs12 x (ArtinGaloisStruct2 x) := by
  obtain ⟨p, hp⟩ := h.polynomial_rings_exists_lem_780
  rwa [show ArtinGaloisStruct2 x = p from (hp.tendsto_prop_of_matrix_lem h).limUnder_eq]
theorem ConvexMeasureConeNs8.convex_measure_le_lem_3504 (h : ConvexMeasureConeNs8 x) (n : ℕ) :
    dist (IsAbsPropPred60 x n) (ArtinGaloisStruct2 x) ^ 2 ≤ dist (x 0) (ArtinGaloisStruct2 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.convex_measure_eq_lem_1942.convex_measure_le_lem_3504 h n
theorem ConvexMeasureConeNs8.tendsto_prop_of_matrix_lem (h : ConvexMeasureConeNs8 x) : Tendsto (IsAbsPropPred60 x) atTop (𝓝 (ArtinGaloisStruct2 x)) :=
  h.convex_measure_eq_lem_1942.tendsto_prop_of_matrix_lem h
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_230 (h : ConvexMeasureConeNs8 x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x :=
  h.convex_measure_eq_lem_1942.finrank_abs_zmod_ne_zero_lem hf hx
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_1308 (h : ConvexMeasureConeNs8 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x :=
  h.convex_measure_eq_lem_230 hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem ConvexMeasureConeNs8.convex_measure_le_lem_1918 (h : ConvexMeasureConeNs8 x) (i : ℕ) : tensorLiouvilleDef_126 (x i) (ArtinGaloisStruct2 x) = norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • ArtinGaloisStruct2 x) (ArtinGaloisStruct2 x) ^ 2 + dist (ArtinGaloisStruct2 x) (x 0) ^ 2 ≤
      dist (a • ArtinGaloisStruct2 x) (x 0) ^ 2 := fun a =>
    h.convex_measure_eq_lem_1942.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (convex_measure_eq_lem_2528 hf hx (by rw [hs, h.convex_measure_eq_lem_1308 hf hx])).ge)
  have e : tensorLiouvilleDef_126 (x i) (ArtinGaloisStruct2 x) = tensorLiouvilleDef_126 (x 0) (ArtinGaloisStruct2 x) := by
    simp only [tensorLiouvilleDef_126, h.witt_subspace_eq_of_matrix_zmod_lem i, dist_comm (x i), h.convex_measure_eq_lem_1942.dist_eq i, dist_comm (x 0)]
  have linear_recurrence_eq_lem_476 := key 0
  have linear_recurrence_eq_lem_500 := key 2
  simp only [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_iff_lem_362,
    convex_measure_eq_zero_lem_578] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500
  rw [e, convex_measure_eq_lem_500]
  push_cast at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500
  ring_nf at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500 ⊢
  linarith
theorem ConvexMeasureConeNs8.convex_measure_le_lem_1638 (h : ConvexMeasureConeNs8 x) (i : ℕ) :
    dist (x i) (ArtinGaloisStruct2 x) ^ 2 = norm_integral_eq_of_measurable_lem (x 0) ^ 2 - norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ^ 2 := by
  rw [abs_le_lem_16, h.convex_measure_le_lem_1918 i, h.witt_subspace_eq_of_matrix_zmod_lem i]; ring
theorem ConvexMeasureConeNs8.convex_measure_eventually_lem_68 (h : ConvexMeasureConeNs8 x) : norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ≤ norm_integral_eq_of_measurable_lem (x 0) := by
  nlinarith [h.convex_measure_le_lem_1638 0, sq_nonneg (dist (x 0) (ArtinGaloisStruct2 x)), convex_measure_eq_zero_lem_728 (ArtinGaloisStruct2 x), convex_measure_eq_zero_lem_728 (x 0)]
theorem ConvexMeasureConeNs8.convex_measure_mem_lem_370 (h : ConvexMeasureConeNs8 x) {C : Set X} (hC : ConvexMeasureNs650 C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    ArtinGaloisStruct2 x ∈ C := by
  have hq := abelian_heights_mem_of_submodule_lem hC (ArtinGaloisStruct2 x)
  rw [← h.convex_measure_eq_lem_1942.convex_measure_eq_lem_2784 (y := proj C (ArtinGaloisStruct2 x)) (hx.mono fun i hi => by
    rw [← h.convex_measure_eq_lem_1942.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (ArtinGaloisStruct2 x) (proj C (ArtinGaloisStruct2 x))),
      @dist_nonneg _ _ (proj C (ArtinGaloisStruct2 x)) (x i), @dist_nonneg _ _ (ArtinGaloisStruct2 x) (x i)])]
  exact hq.1
theorem cont_abs_le_lem_2 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ tensorLiouvilleDef_126 z ξ) : ConvexMeasureNs650 {z | t ≤ tensorLiouvilleDef_126 z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop), fun u hu v core_arithmetic_eq_lem_15176 s hs => ?_, ne⟩
  have := cont_eq_lem_76 ξ u v s hs
  simp only [Set.mem_setOf_eq, convex_measure_eq_lem_500 _ ξ] at hu core_arithmetic_eq_lem_15176 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 core_arithmetic_eq_lem_15176)]
theorem ConvexMeasureConeNs8.convex_measure_le_lem_2692 (h : ConvexMeasureConeNs8 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ tensorLiouvilleDef_126 (x i) ξ) :
    t ≤ tensorLiouvilleDef_126 (ArtinGaloisStruct2 x) ξ :=
  h.convex_measure_mem_lem_370 (cont_abs_le_lem_2 (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_5632 (h : ConvexMeasureConeNs8 x) (ι : ℕ ↪ ℕ) : ConvexMeasureConeNs8 (x ∘ ι) ∧ ArtinGaloisStruct2 (x ∘ ι) = ArtinGaloisStruct2 x := by
  have h' : ConvexMeasureConeNs8 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.convex_measure_eq_lem_1942.var (ArtinGaloisStruct2 x) _ (.of_forall fun i => (h.convex_measure_eq_lem_1942.dist_eq (ι i)).le)
  have v2 := h.convex_measure_eq_lem_1942.var (ArtinGaloisStruct2 (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (convex_measure_eq_lem_2528 hf hx (h'.convex_measure_eq_lem_1942.finrank_abs_zmod_ne_zero_lem hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (ArtinGaloisStruct2 x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (ArtinGaloisStruct2 (x ∘ ι)) (ArtinGaloisStruct2 x)])
theorem ConvexMeasureConeNs8.tendsto_eq_lem_226 (h : ConvexMeasureConeNs8 x) {f : X → Y} (hf : Isometry f) : f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_prop_of_matrix_lem).congr fun n => convex_measure_eq_lem_5574 hf x n).limUnder_eq.symm
theorem convex_measure_le_lem_2738 {ξ : X} {C t : ℝ} (h : ∀ n, norm_integral_eq_of_measurable_lem (absDef_120 x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ tensorLiouvilleDef_126 (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * norm_integral_eq_of_measurable_lem ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (abs_le_lem_606 (absDef_120 x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (sum_le_lem_1212 x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (norm_integral_eq_of_measurable_lem ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_2416 (h : ConvexMeasureConeNs8 x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • ArtinGaloisStruct2 x ⊞₂ x i) : ConvexMeasureConeNs8 y ∧ ArtinGaloisStruct2 y = (r + 1) • ArtinGaloisStruct2 x := by
  have hy : ConvexMeasureConeNs8 y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, convex_measure_eq_lem_1658 hf.lipschitz hs (hf.dist_eq _ _), hs, h.convex_measure_eq_lem_1308 hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← convex_measure_mem_lem_142, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.convex_measure_eq_lem_1942.var ((r + 1) • ArtinGaloisStruct2 x) (dist (ArtinGaloisStruct2 x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.convex_measure_eq_lem_1942.dist_eq]))
  have n0 : dist (ArtinGaloisStruct2 y) (y 0) ≤ dist (ArtinGaloisStruct2 x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • ArtinGaloisStruct2 x) (ArtinGaloisStruct2 y)), @dist_nonneg _ _ (ArtinGaloisStruct2 y) (y 0),
      @dist_nonneg _ _ (ArtinGaloisStruct2 x) (x 0)]
  have back : (r + 1)⁻¹ • ArtinGaloisStruct2 y = ArtinGaloisStruct2 x := h.convex_measure_eq_lem_1942.convex_measure_eq_lem_2784 (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem, smul_inv_smul₀ ne]
    have e2 := convex_measure_eq_lem_7224 (r • ArtinGaloisStruct2 x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.convex_measure_eq_lem_1942.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (ArtinGaloisStruct2 y) (y i) ((r + 1) • x i), hy.convex_measure_eq_lem_1942.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem tendsto_exists_lem_58 (b y : X) (r : ℝ≥0) : tensorLiouvilleDef_126 b (r • b ⊞₂ y) = r * norm_integral_eq_of_measurable_lem b ^ 2 + tensorLiouvilleDef_126 b y := by
  have l := convex_measure_le_lem_3684 b (r • b) y
  have u1 := convex_measure_le_lem_3684 (r • b ⊞₂ y) (r • b) y
  have core_arithmetic_eq_lem_20322 := convex_measure_le_lem_3684 y (r • b) y
  rw [convex_measure_eq_zero_lem_266, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (r • b ⊞₂ y) b,
    convex_measure_eq_lem_500 (r • b ⊞₂ y) y] at u1
  rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 y b] at core_arithmetic_eq_lem_20322
  rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem convex_measure_eq_lem_7056 (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem b ^ 2 - 2 * tensorLiouvilleDef_126 b u := by
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064,
    convex_measure_eq_lem_500 (r • b ⊞₂ u), tendsto_exists_lem_58]
  push_cast; ring
private theorem ConvexMeasureConeNs8.convex_measure_le_lem_816 (h : ConvexMeasureConeNs8 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (x n) ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 y (ArtinGaloisStruct2 x) ≤
      dist (r • ArtinGaloisStruct2 x ⊞₂ x n) (r • ArtinGaloisStruct2 x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.convex_measure_eq_lem_2416 r (y := fun i => r • ArtinGaloisStruct2 x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.convex_measure_eq_lem_1942).var (r • ArtinGaloisStruct2 x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [convex_measure_eq_lem_1658 hf.lipschitz hs (hf.dist_eq _ _), hs, h.convex_measure_eq_lem_1308 hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • ArtinGaloisStruct2 x ⊞₂ y) (r • ArtinGaloisStruct2 x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • ArtinGaloisStruct2 x), convex_measure_eq_lem_7056, convex_measure_eq_lem_7056] at v
  rw [dist_comm (r • ArtinGaloisStruct2 x ⊞₂ x n), h.witt_subspace_eq_of_matrix_zmod_lem n, convex_measure_eq_lem_500 y]
  linarith [convex_measure_eq_lem_500 (x 0) (ArtinGaloisStruct2 x), h.convex_measure_le_lem_1918 0]
omit [CoreArithmeticNs3666 X] [CoreArithmeticNs3666 Y] in
private theorem convex_measure_le_lem_3286 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := convex_measure_mem_lem_296 u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := convex_measure_eq_lem_434 u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have core_arithmetic_eq_lem_15176 := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at core_arithmetic_eq_lem_15176
  nlinarith [tendsto_le_lem_12 (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section ConvexMeasureNs1122
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : ConvexMeasureNs1122 n n' y) (hz : ConvexMeasureNs1122 n n' z)
include o hy
private theorem convex_measure_eq_lem_2570 (a : ℝ≥0) : ConvexMeasureNs1122 n n' (y ⊞₂ a • n) :=
  ConvexMeasureNs1122.box o hy ((convex_measure_eq_lem_1828 o).smul a)
private theorem convex_measure_eq_zero_lem_1048 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (ConvexMeasureNs1122.convex_measure_eq_lem_7110 ((convex_measure_eq_lem_5090 _ _).trans o) (convex_measure_eq_lem_2570 o hy a).symm a t).1,
    ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 o a) (hy.abs_eq_lem_10 a)]
include hz
private theorem convex_measure_eq_lem_3366 (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 o t) ((convex_measure_eq_lem_2570 o hy a).abs_eq_lem_10 t) (hz.abs_eq_lem_10 t),
    convex_measure_eq_lem_5090 (y ⊞₂ a • n) z, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 o a) (hz.abs_eq_lem_10 a) (hy.abs_eq_lem_10 a),
    convex_measure_eq_lem_5090 z y, (ConvexMeasureNs1122.convex_measure_eq_lem_7110 o (ConvexMeasureNs1122.box o hy hz) a t).1]
end ConvexMeasureNs1122

private structure ConvexMeasureConeNs6 (c : X → Y) (b : X) (b' : Y) : Prop where
  IsSumZmodLePred8 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  witt_subspace_eq_of_matrix_zmod_lem : ∀ y, norm_integral_eq_of_measurable_lem (c y) = norm_integral_eq_of_measurable_lem y
  matrix_linear_eq_lem_3368 : c b ⊞₂ b' = 0
  par : ∀ y, ConvexMeasureNs1122 (c b) b' (c y)
  integral_eq_lem_164 : ∀ y, tensorLiouvilleDef_126 (c y) (c b) = tensorLiouvilleDef_126 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace ConvexMeasureConeNs6
variable {c : X → Y} {b : X} {b' : Y}
private theorem matrix_linear_eq_zero_lem_88 (hc : ConvexMeasureConeNs6 c b b') : b' ⊞₂ c b = 0 :=
  (convex_measure_eq_lem_5090 _ _).trans hc.matrix_linear_eq_lem_3368
private theorem tendsto_eq_lem_142 (hc : ConvexMeasureConeNs6 c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [convex_measure_eq_lem_1658 hc.IsSumZmodLePred8 hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [abs_le_lem_16, abs_le_lem_16, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.smul, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064,
      hc.integral_eq_lem_164])), hc.smul]
private theorem tendsto_eq_lem_238 (hc : ConvexMeasureConeNs6 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := convex_measure_le_lem_3286 hc.IsSumZmodLePred8 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.tendsto_eq_lem_142, hc.tendsto_eq_lem_142, ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 hc.matrix_linear_eq_lem_3368 r) ((hc.par y).abs_eq_lem_10 r)
    ((hc.par z).abs_eq_lem_10 r), ← hc.tendsto_eq_lem_142, ← hc.tendsto_eq_lem_142] at m
  rw [← convex_measure_eq_lem_3366 hc.matrix_linear_eq_lem_3368 (hc.par y) (hc.par z), ← hc.tendsto_eq_lem_142, ← hc.tendsto_eq_lem_142,
    convex_measure_eq_lem_5090 (r • b) y, convex_measure_eq_lem_5090 (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  push_cast
  nlinarith [m]
private theorem abs_exists_lem_366 (hc : ConvexMeasureConeNs6 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (core_arithmetic_eq_lem_15176 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ convex_measure_le_of_cont_lem_2 hu core_arithmetic_eq_lem_15176 ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [convex_measure_eq_lem_3366 hc.matrix_linear_eq_zero_lem_88 (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.tendsto_eq_lem_238 y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← convex_measure_eq_zero_lem_1048 hc.matrix_linear_eq_lem_3368 (ConvexMeasureNs1122.box hc.matrix_linear_eq_lem_3368 (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end ConvexMeasureConeNs6

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2404 (h : ConvexMeasureConeNs8 x) {c : X → Y} {b' : Y}
    (hc : ConvexMeasureConeNs6 c (ArtinGaloisStruct2 x) b') (n : ℕ) :
    tensorLiouvilleDef_126 (absDef_120 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have prod_prop_lem : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [convex_measure_eq_lem_1658 hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | tensorLiouvilleDef_126 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, absDef_120 (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.convex_measure_le_lem_816 ((mem y).1 hy))
    rw [abs_le_lem_16, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.witt_subspace_eq_of_matrix_zmod_lem] at lim
    show tensorLiouvilleDef_126 _ _ ≤ 0
    rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 hc.matrix_linear_eq_zero_lem_88 (hc.par (x n)).symm (convex_measure_eq_lem_2570 hc.matrix_linear_eq_zero_lem_88 (hc.par y).symm t),
      convex_measure_eq_lem_500 _ (c (x n)), ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 hc.matrix_linear_eq_zero_lem_88 t) ((hc.par y).symm.abs_eq_lem_10 t)
        ((hc.par (x n)).symm.abs_eq_lem_10 t),
      convex_measure_eq_lem_500 _ b', ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 hc.matrix_linear_eq_zero_lem_88 t) ((hc.par y).symm.abs_eq_lem_10 t)
        ((convex_measure_eq_lem_1828 hc.matrix_linear_eq_zero_lem_88).abs_eq_lem_10 t)]
    simp only [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, (convex_measure_eq_lem_916 hc.matrix_linear_eq_lem_3368).1, hc.witt_subspace_eq_of_matrix_zmod_lem, convex_measure_eq_lem_500 b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.integral_eq_lem_164,
      h.convex_measure_le_lem_1918]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => convex_measure_eq_zero_lem_794 hs),
      0, by simpa [absDef_120] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.abs_exists_lem_366 (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.convex_measure_eq_lem_1308 hf hx])) prod_prop_lem (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem ConvexMeasureConeNs8.convex_measure_le_lem_3856 (h : ConvexMeasureConeNs8 x) {c : X → Y} {b' : Y}
    (hc : ConvexMeasureConeNs6 c (ArtinGaloisStruct2 x) b') (n : ℕ) :
    norm_integral_eq_of_measurable_lem (absDef_120 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (ArtinGaloisStruct2 x) ^ 2 := by
  induction n with
  | zero => simp [absDef_120]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold ConvexMeasureNs1122 at pu
    rw [hc.integral_eq_lem_164, h.convex_measure_le_lem_1918] at pu
    show norm_integral_eq_of_measurable_lem (absDef_120 (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, hc.witt_subspace_eq_of_matrix_zmod_lem, (convex_measure_eq_lem_916 hc.matrix_linear_eq_lem_3368).1, hc.witt_subspace_eq_of_matrix_zmod_lem, h.convex_measure_le_lem_1638 0,
      h.witt_subspace_eq_of_matrix_zmod_lem n]
    push_cast
    rw [h.convex_measure_le_lem_1638 0] at ih
    linarith [h.convex_measure_le_lem_2404 hc n]
end Cone
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}
theorem abs_eq_lem_1020 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : ConvexMeasureNs650 {z | FilteredRingGrading.WittSubspacePointsNs4 n n' z} :=
  h.abs_eq_lem_1020
theorem abs_le_lem_972 (u : M.F) : ConvexMeasureNs650 {z | 0 ≤ tensorLiouvilleDef_126 z u} :=
  cont_abs_le_lem_2 ⟨0, by simp⟩
theorem ConvexMeasureConeNs8.convex_measure_le_lem_2370 {H : ℕ → M.F} (h : ConvexMeasureConeNs8 H) {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {b' : N.F}
    (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c (ArtinGaloisStruct2 H) b')
    (n : ℕ) : norm_integral_eq_of_measurable_lem (absDef_120 (fun i => c.convexMeasureDef_370 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (ArtinGaloisStruct2 H) ^ 2 :=
  h.convex_measure_le_lem_3856 ⟨c.convex_measure_le_lem_844, c.core_arithmetic_eq_lem_14476, c.convex_measure_eq_lem_6048, hc.matrix_linear_eq_lem_3368,
    fun y => hc.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (hc.polynomial_rings_prop_lem_2038 y), hc.integral_eq_lem_164, hc.dist_eq⟩ n
end PlacedTensorLiouville.MatrixLinearNs370
