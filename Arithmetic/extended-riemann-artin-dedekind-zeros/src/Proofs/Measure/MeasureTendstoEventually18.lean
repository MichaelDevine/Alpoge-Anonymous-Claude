module

public import Proofs.Measure.MeasureFilterNnrealDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Cone
variable {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y]
  [AuxNs355 Y]
def AuxNs881 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def aux_decl_19 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (auxDef_12919 x)
def auxDef_2712 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => auxDef_2712 x n ⊞₂ x n
theorem aux_eq_lem_14868 (x : ℕ → X) (n : ℕ) : auxDef_2712 x n = aux_sym_5842 x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem nnreal_eq_lem_19 (x : ℕ → X) (n : ℕ) :
    auxDef_2712 x (n + 1) = ((n : ℝ≥0) + 1) • auxDef_12919 x n := by
  rw [aux_eq_lem_14868, nnreal_eq_lem_61, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem finset_sum_le_lem_106 (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, aux_sym_6129 (x i) ξ ≤ aux_sym_6129 (auxDef_2712 x n) ξ := by
  simpa only [aux_sym_876 ξ, aux_eq_lem_14868] using finset_sum_le_lem_19 ξ x n
variable {x : ℕ → X}

private structure AuxNs2536 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [AuxNs355 X] in
private theorem eq_zero_of_nnreal_lem_36 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [AuxNs355 X] in
theorem AuxNs881.aux_sym_4301 (h : AuxNs881 x) (i : ℕ) : aux_sym_2804 (x i) = aux_sym_2804 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [aux_sym_2804, hx, eq_zero_of_nnreal_lem_36 hs] using hf.dist_eq (x 0) 0
omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem dist_eq_lem_46 {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def aux_sym_2528 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; finsetDef_384 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_lem_196 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem AuxNs881.dist_eq_lem_69 (h : AuxNs881 x) {n i : ℕ} (hi : i ≤ n) :
    dist (aux_sym_2528 x n) (x i) = dist (aux_sym_2528 x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine dist_eq_lem_46 hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [aux_sym_2528, aux_eq_lem_14478 _ _ _ w (sum_lem_196 n) hf]
  simp only [hx]
  exact eq_of_finset_lem_387 _ _ x w (sum_lem_196 n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem AuxNs881.dist_finset_le_lem_13 (h : AuxNs881 x) (n : ℕ) (y : X) :
    dist y (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (aux_sym_2528 x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (aux_sym_2528 x n) (x i) ^ 2 ≤ _ :=
    dist_sum_le_lem_30 _ _ x (fun _ _ => by positivity) (sum_lem_196 n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.dist_eq_lem_69 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, sum_lem_196,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem AuxNs881.dist_le_lem_238 (h : AuxNs881 x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.dist_finset_le_lem_13 n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem AuxNs881.aux_lem_15792 (h : AuxNs881 x) : CauchySeq (aux_sym_2528 x) := by
  have key : ∀ n m, n ≤ m →
      dist (aux_sym_2528 x m) (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤ dist (aux_sym_2528 x m) (x 0) ^ 2 :=
    fun n m hnm => h.dist_le_lem_238 n fun i hi => h.dist_eq_lem_69 (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (aux_sym_2528 x n) (x 0) ^ 2) :=
    ⟨aux_sym_2804 (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.dist_le_lem_238 n (y := 0) fun i _ => (dist_comm _ _).trans (h.aux_sym_4301 i)
      nlinarith [sq_nonneg (dist 0 (aux_sym_2528 x n))]⟩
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
private theorem AuxNs881.aux_lem_30106 (h : AuxNs881 x) : ∃ p, AuxNs2536 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.aux_lem_15792
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.dist_eq_lem_69 hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.dist_finset_le_lem_13 n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem AuxNs2536.eq_of_eventually_filter_lem_12 {p y : X} (hp : AuxNs2536 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem AuxNs2536.aux_decl_66 {p : X} (hp : AuxNs2536 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.eq_of_eventually_filter_lem_12 (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem AuxNs2536.dist_le_lem_311 {p : X} (hp : AuxNs2536 x p) (h : AuxNs881 x) (n : ℕ) :
    dist (auxDef_12919 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_le_lem_186 n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (dist_eq_lem_46 hf hx ?_).le
  rw [aux_eq_lem_12222 hf]
  exact dist_le_zero.1 (dist_le_lem_25 (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem AuxNs2536.tendsto_nhds_lem_8 {p : X} (hp : AuxNs2536 x p) (h : AuxNs881 x) :
    Tendsto (auxDef_12919 x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.dist_le_lem_311 h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem AuxNs881.aux_lem_8263 (h : AuxNs881 x) : AuxNs2536 x (aux_decl_19 x) := by
  obtain ⟨p, hp⟩ := h.aux_lem_30106
  rwa [show aux_decl_19 x = p from (hp.tendsto_nhds_lem_8 h).limUnder_eq]
theorem AuxNs881.dist_le_lem_311 (h : AuxNs881 x) (n : ℕ) :
    dist (auxDef_12919 x n) (aux_decl_19 x) ^ 2 ≤ dist (x 0) (aux_decl_19 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.aux_lem_8263.dist_le_lem_311 h n
theorem AuxNs881.tendsto_nhds_lem_8 (h : AuxNs881 x) : Tendsto (auxDef_12919 x) atTop (𝓝 (aux_decl_19 x)) :=
  h.aux_lem_8263.tendsto_nhds_lem_8 h
theorem AuxNs881.eq_of_eventually_filter_lem (h : AuxNs881 x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (aux_decl_19 x) = aux_decl_19 x :=
  h.aux_lem_8263.aux_decl_66 hf hx
theorem AuxNs881.aux_eq_lem_2894 (h : AuxNs881 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (aux_decl_19 x) = aux_decl_19 x :=
  h.eq_of_eventually_filter_lem hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem AuxNs881.aux_eq_lem_7410 (h : AuxNs881 x) (i : ℕ) : aux_sym_6129 (x i) (aux_decl_19 x) = aux_sym_2804 (aux_decl_19 x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • aux_decl_19 x) (aux_decl_19 x) ^ 2 + dist (aux_decl_19 x) (x 0) ^ 2 ≤
      dist (a • aux_decl_19 x) (x 0) ^ 2 := fun a =>
    h.aux_lem_8263.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (dist_eq_lem_46 hf hx (by rw [hs, h.aux_eq_lem_2894 hf hx])).ge)
  have e : aux_sym_6129 (x i) (aux_decl_19 x) = aux_sym_6129 (x 0) (aux_decl_19 x) := by
    simp only [aux_sym_6129, h.aux_sym_4301 i, dist_comm (x i), h.aux_lem_8263.dist_eq i, dist_comm (x 0)]
  have aux_sym_5270 := key 0
  have aux_sym_5555 := key 2
  simp only [dist_lem, aux_eq_lem_14871, aux_sym_1725, aux_sym_2604, aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_zero_lem_2150,
    aux_eq_zero_lem_1076] at aux_sym_5270 aux_sym_5555
  rw [e, aux_sym_876]
  push_cast at aux_sym_5270 aux_sym_5555
  ring_nf at aux_sym_5270 aux_sym_5555 ⊢
  linarith
theorem AuxNs881.dist_eq_lem_56 (h : AuxNs881 x) (i : ℕ) :
    dist (x i) (aux_decl_19 x) ^ 2 = aux_sym_2804 (x 0) ^ 2 - aux_sym_2804 (aux_decl_19 x) ^ 2 := by
  rw [dist_lem, h.aux_eq_lem_7410 i, h.aux_sym_4301 i]; ring
theorem AuxNs881.aux_le_lem_4744 (h : AuxNs881 x) : aux_sym_2804 (aux_decl_19 x) ≤ aux_sym_2804 (x 0) := by
  nlinarith [h.dist_eq_lem_56 0, sq_nonneg (dist (x 0) (aux_decl_19 x)), aux_sym_6881 (aux_decl_19 x), aux_sym_6881 (x 0)]
theorem AuxNs881.mem_of_eventually_filter_lem (h : AuxNs881 x) {C : Set X} (hC : AuxNs2133 C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    aux_decl_19 x ∈ C := by
  have hq := aux_lem_5750 hC (aux_decl_19 x)
  rw [← h.aux_lem_8263.eq_of_eventually_filter_lem_12 (y := proj C (aux_decl_19 x)) (hx.mono fun i hi => by
    rw [← h.aux_lem_8263.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (aux_decl_19 x) (proj C (aux_decl_19 x))),
      @dist_nonneg _ _ (proj C (aux_decl_19 x)) (x i), @dist_nonneg _ _ (aux_decl_19 x) (x i)])]
  exact hq.1
theorem aux_le_lem_5643 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ aux_sym_6129 z ξ) : AuxNs2133 {z | t ≤ aux_sym_6129 z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold aux_sym_6129 aux_sym_2804; fun_prop), fun u hu v aux_sym_6589 s hs => ?_, ne⟩
  have := aux_lem_5031 ξ u v s hs
  simp only [Set.mem_setOf_eq, aux_sym_876 _ ξ] at hu aux_sym_6589 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 aux_sym_6589)]
theorem AuxNs881.le_of_eventually_filter_lem_16 (h : AuxNs881 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ aux_sym_6129 (x i) ξ) :
    t ≤ aux_sym_6129 (aux_decl_19 x) ξ :=
  h.mem_of_eventually_filter_lem (aux_le_lem_5643 (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem AuxNs881.aux_eq_lem_12354 (h : AuxNs881 x) (ι : ℕ ↪ ℕ) : AuxNs881 (x ∘ ι) ∧ aux_decl_19 (x ∘ ι) = aux_decl_19 x := by
  have h' : AuxNs881 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.aux_lem_8263.var (aux_decl_19 x) _ (.of_forall fun i => (h.aux_lem_8263.dist_eq (ι i)).le)
  have v2 := h.aux_lem_8263.var (aux_decl_19 (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (dist_eq_lem_46 hf hx (h'.aux_lem_8263.aux_decl_66 hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (aux_decl_19 x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (aux_decl_19 (x ∘ ι)) (aux_decl_19 x)])
theorem AuxNs881.aux_eq_lem_5912 (h : AuxNs881 x) {f : X → Y} (hf : Isometry f) : f (aux_decl_19 x) = aux_decl_19 (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_nhds_lem_8).congr fun n => aux_eq_lem_12222 hf x n).limUnder_eq.symm
theorem aux_le_lem_6727 {ξ : X} {C t : ℝ} (h : ∀ n, aux_sym_2804 (auxDef_2712 x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ aux_sym_6129 (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * aux_sym_2804 ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (aux_le_lem_2748 (auxDef_2712 x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (finset_sum_le_lem_106 x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (aux_sym_2804 ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem AuxNs881.eq_of_nnreal_lem_167 (h : AuxNs881 x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • aux_decl_19 x ⊞₂ x i) : AuxNs881 y ∧ aux_decl_19 y = (r + 1) • aux_decl_19 x := by
  have hy : AuxNs881 y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, eq_of_dist_nnreal_lem_2 hf.lipschitz hs (hf.dist_eq _ _), hs, h.aux_eq_lem_2894 hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← aux_sym_2792, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.aux_lem_8263.var ((r + 1) • aux_decl_19 x) (dist (aux_decl_19 x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (dist_lem_19 _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.aux_lem_8263.dist_eq]))
  have n0 : dist (aux_decl_19 y) (y 0) ≤ dist (aux_decl_19 x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • aux_decl_19 x) (aux_decl_19 y)), @dist_nonneg _ _ (aux_decl_19 y) (y 0),
      @dist_nonneg _ _ (aux_decl_19 x) (x 0)]
  have back : (r + 1)⁻¹ • aux_decl_19 y = aux_decl_19 x := h.aux_lem_8263.eq_of_eventually_filter_lem_12 (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← aux_sym_10020.dist_eq_of_nnreal_lem, smul_inv_smul₀ ne]
    have e2 := dist_lem_19 (r • aux_decl_19 x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_lem_8263.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (aux_decl_19 y) (y i) ((r + 1) • x i), hy.aux_lem_8263.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem eq_of_nnreal_lem_460 (b y : X) (r : ℝ≥0) : aux_sym_6129 b (r • b ⊞₂ y) = r * aux_sym_2804 b ^ 2 + aux_sym_6129 b y := by
  have l := aux_lem_27896 b (r • b) y
  have u1 := aux_lem_27896 (r • b ⊞₂ y) (r • b) y
  have aux_sym_8753 := aux_lem_27896 y (r • b) y
  rw [aux_sym_2604, aux_eq_lem_15214, aux_eq_lem_14871, aux_sym_1725, eq_of_nnreal_lem_359, aux_sym_876 (r • b ⊞₂ y) b,
    aux_sym_876 (r • b ⊞₂ y) y] at u1
  rw [eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876 y b] at aux_sym_8753
  rw [eq_of_nnreal_lem_359, aux_sym_2604] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem dist_eq_of_nnreal_lem_16 (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = aux_sym_2804 u ^ 2 + aux_sym_2804 b ^ 2 - 2 * aux_sym_6129 b u := by
  rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_1725, eq_of_nnreal_lem_359,
    aux_sym_876 (r • b ⊞₂ u), eq_of_nnreal_lem_460]
  push_cast; ring
private theorem AuxNs881.dist_le_of_eventually_filter_lem_2 (h : AuxNs881 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    aux_sym_2804 (x n) ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 y (aux_decl_19 x) ≤
      dist (r • aux_decl_19 x ⊞₂ x n) (r • aux_decl_19 x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.eq_of_nnreal_lem_167 r (y := fun i => r • aux_decl_19 x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.aux_lem_8263).var (r • aux_decl_19 x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [eq_of_dist_nnreal_lem_2 hf.lipschitz hs (hf.dist_eq _ _), hs, h.aux_eq_lem_2894 hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • aux_decl_19 x ⊞₂ y) (r • aux_decl_19 x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • aux_decl_19 x), dist_eq_of_nnreal_lem_16, dist_eq_of_nnreal_lem_16] at v
  rw [dist_comm (r • aux_decl_19 x ⊞₂ x n), h.aux_sym_4301 n, aux_sym_876 y]
  linarith [aux_sym_876 (x 0) (aux_decl_19 x), h.aux_eq_lem_7410 0]
omit [aux_sym_10020 X] [aux_sym_10020 Y] in
private theorem dist_le_lem_290 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := dist_eq_lem_81 u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := dist_eq_lem_7 u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have aux_sym_6589 := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at aux_sym_6589
  nlinarith [dist_le_lem_113 (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section aux_sym_5591
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : aux_sym_5591 n n' y) (hz : aux_sym_5591 n n' z)
include o hy
private theorem of_nnreal_lem_161 (a : ℝ≥0) : aux_sym_5591 n n' (y ⊞₂ a • n) :=
  aux_sym_5591.box o hy ((aux_lem_7677 o).smul a)
private theorem eq_of_nnreal_lem_496 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (aux_sym_5591.eq_of_nnreal_lem_505 ((aux_sym_7494 _ _).trans o) (of_nnreal_lem_161 o hy a).symm a t).1,
    aux_sym_5591.aux_lem_114 (aux_lem_20007 o a) (hy.aux_lem_238 a)]
include hz
private theorem eq_of_nnreal_lem_234 (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← aux_sym_5591.aux_lem_58 (aux_lem_20007 o t) ((of_nnreal_lem_161 o hy a).aux_lem_238 t) (hz.aux_lem_238 t),
    aux_sym_7494 (y ⊞₂ a • n) z, ← aux_sym_5591.aux_lem_58 (aux_lem_20007 o a) (hz.aux_lem_238 a) (hy.aux_lem_238 a),
    aux_sym_7494 z y, (aux_sym_5591.eq_of_nnreal_lem_505 o (aux_sym_5591.box o hy hz) a t).1]
end aux_sym_5591

private structure AuxNs410 (c : X → Y) (b : X) (b' : Y) : Prop where
  aux_sym_10973 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  aux_sym_4301 : ∀ y, aux_sym_2804 (c y) = aux_sym_2804 y
  aux_sym_2786 : c b ⊞₂ b' = 0
  par : ∀ y, aux_sym_5591 (c b) b' (c y)
  aux_sym_4277 : ∀ y, aux_sym_6129 (c y) (c b) = aux_sym_6129 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace AuxNs410
variable {c : X → Y} {b : X} {b' : Y}
private theorem aux_sym_1109 (hc : AuxNs410 c b b') : b' ⊞₂ c b = 0 :=
  (aux_sym_7494 _ _).trans hc.aux_sym_2786
private theorem eq_of_nnreal_lem_119 (hc : AuxNs410 c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [eq_of_dist_nnreal_lem_2 hc.aux_sym_10973 hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_lem, dist_lem, hc.aux_sym_4301, hc.aux_sym_4301, hc.smul, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359,
      hc.aux_sym_4277])), hc.smul]
private theorem tendsto_nhds_lem_123 (hc : AuxNs410 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := dist_le_lem_290 hc.aux_sym_10973 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.eq_of_nnreal_lem_119, hc.eq_of_nnreal_lem_119, aux_sym_5591.dist_lem_19 (aux_lem_20007 hc.aux_sym_2786 r) ((hc.par y).aux_lem_238 r)
    ((hc.par z).aux_lem_238 r), ← hc.eq_of_nnreal_lem_119, ← hc.eq_of_nnreal_lem_119] at m
  rw [← eq_of_nnreal_lem_234 hc.aux_sym_2786 (hc.par y) (hc.par z), ← hc.eq_of_nnreal_lem_119, ← hc.eq_of_nnreal_lem_119,
    aux_sym_7494 (r • b) y, aux_sym_7494 (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, aux_sym_10020.dist_eq_of_nnreal_lem]
  push_cast
  nlinarith [m]
private theorem nnreal_eq_lem_63 (hc : AuxNs410 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (aux_sym_6589 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ continuous_lem_69 hu aux_sym_6589 ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [eq_of_nnreal_lem_234 hc.aux_sym_1109 (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.tendsto_nhds_lem_123 y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← eq_of_nnreal_lem_496 hc.aux_sym_2786 (aux_sym_5591.box hc.aux_sym_2786 (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (dist_lem_19 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end AuxNs410

private theorem AuxNs881.aux_le_lem_5952 (h : AuxNs881 x) {c : X → Y} {b' : Y}
    (hc : AuxNs410 c (aux_decl_19 x) b') (n : ℕ) :
    aux_sym_6129 (auxDef_2712 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have aux_sym_903 : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [eq_of_dist_nnreal_lem_2 hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | aux_sym_6129 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold aux_sym_6129 aux_sym_2804; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, auxDef_2712 (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.dist_le_of_eventually_filter_lem_2 ((mem y).1 hy))
    rw [dist_lem, hc.aux_sym_4301, hc.aux_sym_4301] at lim
    show aux_sym_6129 _ _ ≤ 0
    rw [aux_sym_5591.aux_lem_27896 hc.aux_sym_1109 (hc.par (x n)).symm (of_nnreal_lem_161 hc.aux_sym_1109 (hc.par y).symm t),
      aux_sym_876 _ (c (x n)), aux_sym_5591.aux_lem_27896 (aux_lem_20007 hc.aux_sym_1109 t) ((hc.par y).symm.aux_lem_238 t)
        ((hc.par (x n)).symm.aux_lem_238 t),
      aux_sym_876 _ b', aux_sym_5591.aux_lem_27896 (aux_lem_20007 hc.aux_sym_1109 t) ((hc.par y).symm.aux_lem_238 t)
        ((aux_lem_7677 hc.aux_sym_1109).aux_lem_238 t)]
    simp only [eq_of_nnreal_lem_359, aux_sym_2604, (dist_eq_lem_16 hc.aux_sym_2786).1, hc.aux_sym_4301, aux_sym_876 b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.aux_sym_4277,
      h.aux_eq_lem_7410]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => eq_zero_of_nnreal_lem_36 hs),
      0, by simpa [auxDef_2712] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.nnreal_eq_lem_63 (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.aux_eq_lem_2894 hf hx])) aux_sym_903 (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem AuxNs881.dist_le_lem_340 (h : AuxNs881 x) {c : X → Y} {b' : Y}
    (hc : AuxNs410 c (aux_decl_19 x) b') (n : ℕ) :
    aux_sym_2804 (auxDef_2712 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (aux_decl_19 x) ^ 2 := by
  induction n with
  | zero => simp [auxDef_2712]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold aux_sym_5591 at pu
    rw [hc.aux_sym_4277, h.aux_eq_lem_7410] at pu
    show aux_sym_2804 (auxDef_2712 (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [aux_eq_lem_15214, aux_eq_lem_15214, hc.aux_sym_4301, (dist_eq_lem_16 hc.aux_sym_2786).1, hc.aux_sym_4301, h.dist_eq_lem_56 0,
      h.aux_sym_4301 n]
    push_cast
    rw [h.dist_eq_lem_56 0] at ih
    linarith [h.aux_le_lem_5952 hc n]
end Cone
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}
theorem aux_lem_22179 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') : AuxNs2133 {z | aux_sym_6440.AuxNs5301 n n' z} :=
  h.aux_lem_22179
theorem aux_le_lem_4333 (u : M.F) : AuxNs2133 {z | 0 ≤ aux_sym_6129 z u} :=
  aux_le_lem_5643 ⟨0, by simp⟩
theorem AuxNs881.dist_le_lem_219 {H : ℕ → M.F} (h : AuxNs881 H) {c : aux_sym_3844.AuxStruct334 M N} {b' : N.F}
    (hc : aux_sym_3844.AuxNs2751 c (aux_decl_19 H) b')
    (n : ℕ) : aux_sym_2804 (auxDef_2712 (fun i => c.aux_sym_4638 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (aux_decl_19 H) ^ 2 :=
  h.dist_le_lem_340 ⟨c.aux_lem_6366, c.eq_of_nnreal_lem_300, c.aux_eq_lem_13179, hc.aux_sym_2786,
    fun y => hc.aux_sym_2786.aux_iff_lem_232.1 (hc.aux_sym_10934 y), hc.aux_sym_4277, hc.dist_eq⟩ n
end aux_sym_4249.aux_sym_1256
