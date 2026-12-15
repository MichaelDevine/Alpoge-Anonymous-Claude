module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y]
def ConvexMeasureConeNs8 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def ArtinGaloisStruct2 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (IsAbsPropPred60 x)
def absDef_120 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => absDef_120 x n ⊞₂ x n
theorem abs_eq_lem_1392 (x : ℕ → X) (n : ℕ) : absDef_120 x n = abs_eq_zero_lem_246 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [absDef_120, abs_eq_zero_lem_246, ih]
theorem sum_le_lem_308 (x : ℕ → X) (n : ℕ) : absDef_120 x (n + 1) = ((n : ℝ≥0) + 1) • IsAbsPropPred60 x n := by
  rw [sum_le_lem_972, abs_eq_lem_1392, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_le_lem_1212 (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, tensorLiouvilleDef_126 (x i) ξ ≤ tensorLiouvilleDef_126 (absDef_120 x n) ξ := by
  simpa only [abs_eq_lem_1392, convex_measure_eq_lem_500 ξ] using sum_le_lem_286 ξ x n
variable {x : ℕ → X}

private structure ConvexMeasureConeNs12 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [CoreArithmeticNs176 X] in
private theorem convex_measure_eq_zero_lem_794 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [CoreArithmeticNs176 X] in
theorem ConvexMeasureConeNs8.witt_subspace_eq_of_matrix_zmod_lem (h : ConvexMeasureConeNs8 x) (i : ℕ) : norm_integral_eq_of_measurable_lem (x i) = norm_integral_eq_of_measurable_lem (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← hf.dist_eq (x 0), hx, convex_measure_eq_zero_lem_794 hs, Equiv.swap_apply_left]

omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem convex_measure_eq_lem_2528 {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def IsPolynomialRingsExistsPred102 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; convexMeasureDef_750 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem card_sum_le_lem_136 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_3570 (h : ConvexMeasureConeNs8 x) {n i : ℕ} (hi : i ≤ n) :
    dist (IsPolynomialRingsExistsPred102 x n) (x i) = dist (IsPolynomialRingsExistsPred102 x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine convex_measure_eq_lem_2528 hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [IsPolynomialRingsExistsPred102, core_arithmetic_eq_lem_22438 _ _ _ pos (card_sum_le_lem_136 n) hf]
  simp only [hx]
  refine core_arithmetic_eq_lem_22018 _ _ _ pos (card_sum_le_lem_136 n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem ConvexMeasureConeNs8.sum_le_lem_1276 (h : ConvexMeasureConeNs8 x) (n : ℕ) (y : X) : dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (IsPolynomialRingsExistsPred102 x n) (x i) ^ 2 ≤ _ :=
    sum_le_lem_1230 _ _ x (fun _ _ => by positivity) (card_sum_le_lem_136 n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.convex_measure_eq_lem_3570 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, card_sum_le_lem_136, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2566 (h : ConvexMeasureConeNs8 x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.sum_le_lem_1276 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, card_sum_le_lem_136, one_mul] at var

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2020 (h : ConvexMeasureConeNs8 x) : CauchySeq (IsPolynomialRingsExistsPred102 x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (IsPolynomialRingsExistsPred102 x m) (IsPolynomialRingsExistsPred102 x n) ^ 2 + dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 ≤ dist (IsPolynomialRingsExistsPred102 x m) (x 0) ^ 2 :=
    fun hnm => h.convex_measure_le_lem_2566 _ fun i hi => h.convex_measure_eq_lem_3570 (hi.trans hnm)
  have mono : Monotone fun n => dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (IsPolynomialRingsExistsPred102 x m) (IsPolynomialRingsExistsPred102 x n))]
  have bdd : BddAbove (Set.range fun n => dist (IsPolynomialRingsExistsPred102 x n) (x 0) ^ 2) := by
    refine ⟨norm_integral_eq_of_measurable_lem (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.convex_measure_le_lem_2566 n (y := 0) fun i _ => (dist_comm _ _).trans (h.witt_subspace_eq_of_matrix_zmod_lem i)
    linarith [sq_nonneg (dist 0 (IsPolynomialRingsExistsPred102 x n))]
  have matrix_linear_le_lem_666 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at matrix_linear_le_lem_666 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := matrix_linear_le_lem_666 (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem ConvexMeasureConeNs8.polynomial_rings_exists_lem_780 (h : ConvexMeasureConeNs8 x) : ∃ p, ConvexMeasureConeNs12 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.convex_measure_le_lem_2020
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.convex_measure_eq_lem_3570 hn
  · have matrixLinearDef_792 : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (matrixLinearDef_792.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.sum_le_lem_1276 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem ConvexMeasureConeNs12.convex_measure_eq_lem_2784 {p y : X} (hp : ConvexMeasureConeNs12 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] in
private theorem ConvexMeasureConeNs12.finrank_abs_zmod_ne_zero_lem {p : X} (hp : ConvexMeasureConeNs12 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.convex_measure_eq_lem_2784 ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem convex_measure_eventually_lem_120 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [CoreArithmeticNs176 X] in
private theorem ConvexMeasureConeNs12.convex_measure_le_lem_1472 {p y : X} (hp : ConvexMeasureConeNs12 x p) (h : ConvexMeasureConeNs8 x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (convex_measure_eq_lem_2528 hf hx (hj f hf hs hx)).le

private theorem ConvexMeasureConeNs12.convex_measure_le_lem_3504 {p : X} (hp : ConvexMeasureConeNs12 x p) (h : ConvexMeasureConeNs8 x) (n : ℕ) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine convex_measure_le_lem_2090 n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.convex_measure_le_lem_1472 h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [convex_measure_eq_lem_5574 hf]
  refine convex_measure_le_lem_264 i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem ConvexMeasureConeNs12.tendsto_prop_of_matrix_lem {p : X} (hp : ConvexMeasureConeNs12 x p) (h : ConvexMeasureConeNs8 x) : Tendsto (IsAbsPropPred60 x) atTop (𝓝 p) := by
  have IsCoreArithmeticLePred472 : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.convex_measure_le_lem_3504 h n)) IsCoreArithmeticLePred472)

private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_1942 (h : ConvexMeasureConeNs8 x) : ConvexMeasureConeNs12 x (ArtinGaloisStruct2 x) := by
  obtain ⟨p, hp⟩ := h.polynomial_rings_exists_lem_780
  rwa [ArtinGaloisStruct2, (hp.tendsto_prop_of_matrix_lem h).limUnder_eq]

theorem ConvexMeasureConeNs8.convex_measure_le_lem_3504 (h : ConvexMeasureConeNs8 x) (n : ℕ) :
    dist (IsAbsPropPred60 x n) (ArtinGaloisStruct2 x) ^ 2 ≤ dist (x 0) (ArtinGaloisStruct2 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.convex_measure_eq_lem_1942.convex_measure_le_lem_3504 h n
theorem ConvexMeasureConeNs8.tendsto_prop_of_matrix_lem (h : ConvexMeasureConeNs8 x) : Tendsto (IsAbsPropPred60 x) atTop (𝓝 (ArtinGaloisStruct2 x)) := h.convex_measure_eq_lem_1942.tendsto_prop_of_matrix_lem h
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_230 (h : ConvexMeasureConeNs8 x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x := h.convex_measure_eq_lem_1942.finrank_abs_zmod_ne_zero_lem hf hx
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_1308 (h : ConvexMeasureConeNs8 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x :=
  h.convex_measure_eq_lem_230 hf ((convex_measure_eventually_lem_120 i j).mono fun n hn => by rw [hx, hn])
theorem ConvexMeasureConeNs8.convex_measure_le_lem_1918 (h : ConvexMeasureConeNs8 x) (i : ℕ) : tensorLiouvilleDef_126 (x i) (ArtinGaloisStruct2 x) = norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ^ 2 := by
  have convex_measure_eq_lem_4730 : ∀ t : ℝ≥0, dist (t • ArtinGaloisStruct2 x) (ArtinGaloisStruct2 x) ^ 2 + dist (ArtinGaloisStruct2 x) (x i) ^ 2 ≤ dist (t • ArtinGaloisStruct2 x) (x i) ^ 2 := fun t =>
    h.convex_measure_eq_lem_1942.convex_measure_le_lem_1472 h (.of_forall fun j f hf hs hx => by rw [hs, h.convex_measure_eq_lem_1308 hf hx])
  have h₀ := convex_measure_eq_lem_4730 0
  have h₂ := convex_measure_eq_lem_4730 2
  simp only [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 (ArtinGaloisStruct2 x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem ConvexMeasureConeNs8.convex_measure_le_lem_1638 (h : ConvexMeasureConeNs8 x) (i : ℕ) : dist (x i) (ArtinGaloisStruct2 x) ^ 2 = norm_integral_eq_of_measurable_lem (x 0) ^ 2 - norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ^ 2 := by
  rw [abs_le_lem_16, h.convex_measure_le_lem_1918, h.witt_subspace_eq_of_matrix_zmod_lem]; ring
theorem ConvexMeasureConeNs8.convex_measure_eventually_lem_68 (h : ConvexMeasureConeNs8 x) : norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 x) ≤ norm_integral_eq_of_measurable_lem (x 0) :=
  le_of_sq_le_sq (by linarith [h.convex_measure_le_lem_1638 0, sq_nonneg (dist (x 0) (ArtinGaloisStruct2 x))]) (convex_measure_eq_zero_lem_728 _)
theorem ConvexMeasureConeNs8.convex_measure_mem_lem_370 (h : ConvexMeasureConeNs8 x) {C : Set X} (hC : ConvexMeasureNs650 C) (hx : ∀ᶠ i in atTop, x i ∈ C) : ArtinGaloisStruct2 x ∈ C := by
  have : proj C (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x := by
    refine h.convex_measure_eq_lem_1942.convex_measure_eq_lem_2784 (hx.mono fun i hi => ?_)
    have := (convex_measure_exists_lem_332 hC).dist_le_mul (ArtinGaloisStruct2 x) (x i)
    rwa [convex_measure_mem_lem_500 hC hi, NNReal.coe_one, one_mul, h.convex_measure_eq_lem_1942.dist_eq] at this
  exact this ▸ abelian_heights_mem_of_submodule_lem_2 hC _
theorem cont_abs_le_lem_2 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ tensorLiouvilleDef_126 z ξ) : ConvexMeasureNs650 {z | t ≤ tensorLiouvilleDef_126 z ξ} := by
  refine ⟨isClosed_le continuous_const (cont_eq_lem_206.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := cont_eq_lem_76 ξ y z s hs
  simp only [Set.mem_ofPred_eq, convex_measure_eq_lem_500 _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem ConvexMeasureConeNs8.convex_measure_le_lem_2692 (h : ConvexMeasureConeNs8 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ tensorLiouvilleDef_126 (x i) ξ) : t ≤ tensorLiouvilleDef_126 (ArtinGaloisStruct2 x) ξ :=
  h.convex_measure_mem_lem_370 (cont_abs_le_lem_2 (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem ConvexMeasureConeNs8.convex_measure_eq_lem_5632 (h : ConvexMeasureConeNs8 x) (ι : ℕ ↪ ℕ) : ConvexMeasureConeNs8 (x ∘ ι) ∧ ArtinGaloisStruct2 (x ∘ ι) = ArtinGaloisStruct2 x := by
  have h' : ConvexMeasureConeNs8 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (ArtinGaloisStruct2 (x ∘ ι)) (x i) = dist (ArtinGaloisStruct2 (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine convex_measure_eq_lem_2528 hf hx (h'.convex_measure_eq_lem_230 hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (convex_measure_eventually_lem_120 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.convex_measure_eq_lem_1942.convex_measure_eq_lem_2784 (.of_forall fun i => ?_)⟩
  have := h'.convex_measure_eq_lem_1942.var (ArtinGaloisStruct2 x) _ (.of_forall fun k => (h.convex_measure_eq_lem_1942.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem ConvexMeasureConeNs8.tendsto_eq_lem_226 (h : ConvexMeasureConeNs8 x) {f : X → Y} (hf : Isometry f) : f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 (f ∘ x) := by
  have lim : Tendsto (IsAbsPropPred60 (f ∘ x)) atTop (𝓝 (f (ArtinGaloisStruct2 x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto_prop_of_matrix_lem).congr fun n => convex_measure_eq_lem_5574 hf x n
  exact lim.limUnder_eq.symm
theorem convex_measure_le_lem_2738 {ξ : X} {C t : ℝ} (h : ∀ n, norm_integral_eq_of_measurable_lem (absDef_120 x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ tensorLiouvilleDef_126 (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * norm_integral_eq_of_measurable_lem ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : C * norm_integral_eq_of_measurable_lem ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ norm_integral_eq_of_measurable_lem (absDef_120 x n) * norm_integral_eq_of_measurable_lem ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((sum_le_lem_1212 x n ξ).trans ((le_abs_self _).trans (abs_le_lem_606 _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (norm_integral_eq_of_measurable_lem ξ))
  nlinarith [mul_lt_mul_of_pos_left matrix_linear_mem_of_mvpoly_poly_lem_134 n0]

private theorem ConvexMeasureConeNs8.convex_measure_eq_lem_2416 (h : ConvexMeasureConeNs8 x) (r : ℝ≥0) :
    ConvexMeasureConeNs8 (fun i => r • ArtinGaloisStruct2 x ⊞₂ x i) ∧ ArtinGaloisStruct2 (fun i => r • ArtinGaloisStruct2 x ⊞₂ x i) = (r + 1) • ArtinGaloisStruct2 x := by
  have h' : ConvexMeasureConeNs8 fun i => r • ArtinGaloisStruct2 x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [convex_measure_eq_lem_1658 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.convex_measure_eq_lem_1308 hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ArtinGaloisStruct2 fun i => r • ArtinGaloisStruct2 x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← convex_measure_mem_lem_142, one_smul]
  have sum_ne_zero_of_abs_lem : ∀ i, dist q (r • ArtinGaloisStruct2 x ⊞₂ x i) ≤ dist (ArtinGaloisStruct2 x) (x 0) := fun i => by
    have := h'.convex_measure_eq_lem_1942.var ((r + 1) • ArtinGaloisStruct2 x) (dist (ArtinGaloisStruct2 x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.convex_measure_eq_lem_1942.dist_eq k] using convex_measure_eq_lem_7224 (r • ArtinGaloisStruct2 x) (ArtinGaloisStruct2 x) (r • ArtinGaloisStruct2 x) (x k))
    rw [← h'.convex_measure_eq_lem_1942.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = ArtinGaloisStruct2 x := by
    refine h.convex_measure_eq_lem_1942.convex_measure_eq_lem_2784 (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := convex_measure_eq_lem_7224 (r • ArtinGaloisStruct2 x) (x i) (r • x i) (x i)
    rw [dist_self, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.convex_measure_eq_lem_1942.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • ArtinGaloisStruct2 x ⊞₂ x i) ((r + 1) • x i)
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem, smul_inv_smul₀ ne]
    push_cast
    linarith [sum_ne_zero_of_abs_lem i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem tendsto_exists_lem_58 (b y : X) (r : ℝ≥0) : tensorLiouvilleDef_126 b (r • b ⊞₂ y) = r * norm_integral_eq_of_measurable_lem b ^ 2 + tensorLiouvilleDef_126 b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : tensorLiouvilleDef_126 (r • b) (r • b ⊞₂ y) = norm_integral_eq_of_measurable_lem (r • b) ^ 2 + tensorLiouvilleDef_126 (r • b) y := by
    rw [tensorLiouvilleDef_126, convex_measure_le_lem_3988, convex_measure_le_lem_3588]; ring
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_6884] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_816 (h : ConvexMeasureConeNs8 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    norm_integral_eq_of_measurable_lem (x n) ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 y (ArtinGaloisStruct2 x) ≤ dist (r • ArtinGaloisStruct2 x ⊞₂ x n) (r • ArtinGaloisStruct2 x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.convex_measure_eq_lem_2416 r
  have le : tensorLiouvilleDef_126 (r • ArtinGaloisStruct2 x ⊞₂ x n) (r • ArtinGaloisStruct2 x ⊞₂ y) ≤ tensorLiouvilleDef_126 ((r + 1) • ArtinGaloisStruct2 x) (r • ArtinGaloisStruct2 x ⊞₂ y) := by
    refine e ▸ h'.convex_measure_le_lem_2692 (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • ArtinGaloisStruct2 x ⊞₂ z) = r • ArtinGaloisStruct2 x ⊞₂ f z := fun z => by
      rw [convex_measure_eq_lem_1658 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.convex_measure_eq_lem_1308 hf hx]
    rw [← convex_measure_eq_lem_5552 hf (convex_measure_eq_zero_lem_794 hs) (r • ArtinGaloisStruct2 x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [convex_measure_eq_lem_1146, tendsto_exists_lem_58] at le
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_6884, convex_measure_eq_lem_500 _ (x n), h.convex_measure_le_lem_1918, convex_measure_eq_lem_500 y]
  push_cast at le
  linarith

omit [CoreArithmeticNs3666 X] [CoreArithmeticNs3666 Y] in
private theorem convex_measure_le_lem_3286 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, convex_measure_mem_lem_296 u v det_eq_lem_278] at h₁
  rw [NNReal.coe_one, one_mul, mid, convex_measure_eq_lem_434 u v det_eq_lem_278] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := tendsto_le_lem_12 (c u) (c v) (c (polynomial_rings_eq_lem_2166 u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section ConvexMeasureNs1122
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : ConvexMeasureNs1122 n n' y) (hz : ConvexMeasureNs1122 n n' z)
include o hy
private theorem convex_measure_eq_lem_2570 (a : ℝ≥0) : ConvexMeasureNs1122 n n' (y ⊞₂ a • n) := hy.box o ((convex_measure_eq_lem_1828 o).smul a)
private theorem convex_measure_eq_zero_lem_1048 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (convex_measure_eq_lem_5090 _ _).trans o
  rw [← (ConvexMeasureNs1122.convex_measure_eq_lem_7110 o' (convex_measure_eq_lem_2570 o hy a).symm a t).1, ConvexMeasureNs1122.witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 o a) (hy.abs_eq_lem_10 a)]
include hz
private theorem convex_measure_eq_lem_3366 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 o t) ((convex_measure_eq_lem_2570 o hy a).abs_eq_lem_10 t) (hz.abs_eq_lem_10 t), convex_measure_eq_lem_5090 _ z,
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 o a) (hz.abs_eq_lem_10 a) (hy.abs_eq_lem_10 a), convex_measure_eq_lem_5090 z, (ConvexMeasureNs1122.convex_measure_eq_lem_7110 o (hy.box o hz) a t).1]
end ConvexMeasureNs1122

private structure ConvexMeasureConeNs6 (c : X → Y) (b : X) (b' : Y) : Prop where
  IsSumZmodLePred8 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  witt_subspace_eq_of_matrix_zmod_lem : ∀ y, norm_integral_eq_of_measurable_lem (c y) = norm_integral_eq_of_measurable_lem y
  matrix_linear_eq_lem_3368 : c b ⊞₂ b' = 0
  par : ∀ y, ConvexMeasureNs1122 (c b) b' (c y)
  integral_eq_lem_164 : ∀ y, tensorLiouvilleDef_126 (c y) (c b) = tensorLiouvilleDef_126 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace ConvexMeasureConeNs6
variable {c : X → Y} {b : X} {b' : Y}
private theorem matrix_linear_eq_zero_lem_88 (hc : ConvexMeasureConeNs6 c b b') : b' ⊞₂ c b = 0 := (convex_measure_eq_lem_5090 _ _).trans hc.matrix_linear_eq_lem_3368
private theorem tendsto_eq_lem_142 (hc : ConvexMeasureConeNs6 c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [convex_measure_eq_lem_1658 hc.IsSumZmodLePred8 hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.smul, convex_measure_eq_lem_5064,
    convex_measure_eq_lem_5064, hc.integral_eq_lem_164]
private theorem tendsto_eq_lem_238 (hc : ConvexMeasureConeNs6 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := convex_measure_le_lem_3286 hc.IsSumZmodLePred8 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.tendsto_eq_lem_142, hc.tendsto_eq_lem_142, ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 hc.matrix_linear_eq_lem_3368 r) ((hc.par y).abs_eq_lem_10 r) ((hc.par z).abs_eq_lem_10 r)]
    at this
  rw [← convex_measure_eq_lem_3366 hc.matrix_linear_eq_lem_3368 (hc.par y) (hc.par z), convex_measure_eq_lem_5090 _ y, convex_measure_eq_lem_5090 _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem abs_exists_lem_366 (hc : ConvexMeasureConeNs6 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (core_arithmetic_eq_lem_15176 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := CoreArithmeticNs3666.box) convex_measure_le_of_cont_lem_2 hu core_arithmetic_eq_lem_15176 ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_eq_lem_238 y z))
    rw [convex_measure_eq_lem_3366 hc.matrix_linear_eq_zero_lem_88 (hc.par y).symm (hc.par z).symm,
      ← convex_measure_eq_zero_lem_1048 hc.matrix_linear_eq_lem_3368 ((hc.par y).box hc.matrix_linear_eq_lem_3368 (hc.par z)) (r + r)]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end ConvexMeasureConeNs6

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_2404 (h : ConvexMeasureConeNs8 x) {c : X → Y} {b' : Y} (hc : ConvexMeasureConeNs6 c (ArtinGaloisStruct2 x) b') (n : ℕ) :
    tensorLiouvilleDef_126 (absDef_120 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (ArtinGaloisStruct2 x) = ArtinGaloisStruct2 x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have convex_measure_eq_lem_4730 : ∀ r : ℝ≥0, r • ArtinGaloisStruct2 x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [convex_measure_eq_lem_1658 hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, absDef_120 (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, convex_measure_eq_lem_4730 0, 0, by rw [hc.smul]; simp [absDef_120]⟩
    | succ m ih =>
      exact hc.abs_exists_lem_366 convex_measure_eq_lem_4730 box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | tensorLiouvilleDef_126 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (cont_eq_lem_206.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : norm_integral_eq_of_measurable_lem (x n) ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 y (ArtinGaloisStruct2 x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.convex_measure_le_lem_816 ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.convex_measure_eq_lem_1308 hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : ConvexMeasureNs1122 b' (c (ArtinGaloisStruct2 x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_1828 hc.matrix_linear_eq_zero_lem_88)
  have level : tensorLiouvilleDef_126 (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [ConvexMeasureNs1122, hc.integral_eq_lem_164, h.convex_measure_le_lem_1918] at h₁
    rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_eq_lem_5946 hc.matrix_linear_eq_zero_lem_88 (hc.par _).symm (convex_measure_eq_lem_1828 hc.matrix_linear_eq_zero_lem_88), convex_measure_eq_zero_lem_266, (convex_measure_eq_lem_916 hc.matrix_linear_eq_lem_3368).1, hc.witt_subspace_eq_of_matrix_zmod_lem,
      convex_measure_eq_lem_500]
    linarith
  have h₂ := hc.par y
  rw [ConvexMeasureNs1122, hc.integral_eq_lem_164] at h₂
  rw [abs_le_lem_16, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.witt_subspace_eq_of_matrix_zmod_lem, convex_measure_eq_lem_500 (c _)] at var
  rw [Set.mem_ofPred_eq, convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 hc.matrix_linear_eq_zero_lem_88 t) ((hc.par y).symm.abs_eq_lem_10 t) (next.abs_eq_lem_10 t),
    convex_measure_eq_lem_5064, level, convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_le_lem_3684 hc.matrix_linear_eq_zero_lem_88 (hc.par _).symm (hc.par y).symm]
  linarith

private theorem ConvexMeasureConeNs8.convex_measure_le_lem_3856 (h : ConvexMeasureConeNs8 x) {c : X → Y} {b' : Y} (hc : ConvexMeasureConeNs6 c (ArtinGaloisStruct2 x) b') (n : ℕ) :
    norm_integral_eq_of_measurable_lem (absDef_120 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (ArtinGaloisStruct2 x) ^ 2 := by
  induction n with
  | zero => simp [absDef_120]
  | succ n ih =>
    have one : norm_integral_eq_of_measurable_lem (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (ArtinGaloisStruct2 x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [ConvexMeasureNs1122, hc.integral_eq_lem_164, h.convex_measure_le_lem_1918] at h₁
      rw [convex_measure_le_lem_3988, (convex_measure_eq_lem_916 hc.matrix_linear_eq_lem_3368).1, hc.witt_subspace_eq_of_matrix_zmod_lem, hc.witt_subspace_eq_of_matrix_zmod_lem, h.witt_subspace_eq_of_matrix_zmod_lem, h.convex_measure_le_lem_1638]
      linarith
    rw [absDef_120, convex_measure_le_lem_3988, one]
    push_cast
    linarith [h.convex_measure_le_lem_2404 hc n]
end Cone
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}
theorem abs_eq_lem_1020 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : ConvexMeasureNs650 {z | FilteredRingGrading.WittSubspacePointsNs4 n n' z} := by
  simpa only [h.polynomial_rings_iff_lem_330, ConvexMeasureNs1122] using abs_eq_zero_lem_22 h
theorem abs_le_lem_972 (u : M.F) : ConvexMeasureNs650 {z | 0 ≤ tensorLiouvilleDef_126 z u} := cont_abs_le_lem_2 ⟨0, (convex_measure_eq_zero_lem_578 u).ge⟩
theorem ConvexMeasureConeNs8.convex_measure_le_lem_2370 {H : ℕ → M.F} (h : ConvexMeasureConeNs8 H) {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {b' : N.F} (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c (ArtinGaloisStruct2 H) b')
    (n : ℕ) : norm_integral_eq_of_measurable_lem (absDef_120 (fun i => c.convexMeasureDef_370 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (ArtinGaloisStruct2 H) ^ 2 :=
  h.convex_measure_le_lem_3856 ⟨convex_measure_eq_lem_5392 c, convex_measure_eq_lem_6384 c, convex_measure_eq_lem_2442 c, hc.matrix_linear_eq_lem_3368, fun y => (hc.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (hc.polynomial_rings_prop_lem_2038 y),
    hc.integral_eq_lem_164, hc.dist_eq⟩ n

end PlacedTensorLiouville.MatrixLinearNs370
