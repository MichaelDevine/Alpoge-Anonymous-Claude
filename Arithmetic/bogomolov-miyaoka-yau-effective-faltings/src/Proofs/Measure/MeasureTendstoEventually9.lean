module

public import Proofs.Measure.MeasureFilterNnrealDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Cone
variable {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y]
def AuxNs881 (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def aux_decl_19 (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (auxDef_12919 x)
def auxDef_2712 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => auxDef_2712 x n ⊞₂ x n
theorem aux_eq_lem_14868 (x : ℕ → X) (n : ℕ) : auxDef_2712 x n = aux_sym_5842 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [auxDef_2712, aux_sym_5842, ih]
theorem nnreal_eq_lem_19 (x : ℕ → X) (n : ℕ) : auxDef_2712 x (n + 1) = ((n : ℝ≥0) + 1) • auxDef_12919 x n := by
  rw [nnreal_eq_lem_61, aux_eq_lem_14868, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem finset_sum_le_lem_106 (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, aux_sym_6129 (x i) ξ ≤ aux_sym_6129 (auxDef_2712 x n) ξ := by
  simpa only [aux_eq_lem_14868, aux_sym_876 ξ] using finset_sum_le_lem_19 ξ x n
variable {x : ℕ → X}

private structure AuxNs2536 (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [AuxNs355 X] in
private theorem eq_zero_of_nnreal_lem_36 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [AuxNs355 X] in
theorem AuxNs881.aux_sym_4301 (h : AuxNs881 x) (i : ℕ) : aux_sym_2804 (x i) = aux_sym_2804 (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [aux_sym_2804, aux_sym_2804, ← hf.dist_eq (x 0), hx, eq_zero_of_nnreal_lem_36 hs, Equiv.swap_apply_left]

omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem dist_eq_lem_46 {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def aux_sym_2528 (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; finsetDef_384 (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_lem_196 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem AuxNs881.dist_eq_lem_69 (h : AuxNs881 x) {n i : ℕ} (hi : i ≤ n) :
    dist (aux_sym_2528 x n) (x i) = dist (aux_sym_2528 x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist_eq_lem_46 hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [aux_sym_2528, aux_eq_lem_14478 _ _ _ pos (sum_lem_196 n) hf]
  simp only [hx]
  refine eq_of_finset_lem_387 _ _ _ pos (sum_lem_196 n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem AuxNs881.dist_finset_le_lem_13 (h : AuxNs881 x) (n : ℕ) (y : X) : dist y (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (aux_sym_2528 x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (aux_sym_2528 x n) (x i) ^ 2 ≤ _ :=
    dist_sum_le_lem_30 _ _ x (fun _ _ => by positivity) (sum_lem_196 n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.dist_eq_lem_69 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, sum_lem_196, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem AuxNs881.dist_le_lem_238 (h : AuxNs881 x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.dist_finset_le_lem_13 n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, sum_lem_196, one_mul] at var

private theorem AuxNs881.aux_lem_15792 (h : AuxNs881 x) : CauchySeq (aux_sym_2528 x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (aux_sym_2528 x m) (aux_sym_2528 x n) ^ 2 + dist (aux_sym_2528 x n) (x 0) ^ 2 ≤ dist (aux_sym_2528 x m) (x 0) ^ 2 :=
    fun hnm => h.dist_le_lem_238 _ fun i hi => h.dist_eq_lem_69 (hi.trans hnm)
  have mono : Monotone fun n => dist (aux_sym_2528 x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (aux_sym_2528 x m) (aux_sym_2528 x n))]
  have bdd : BddAbove (Set.range fun n => dist (aux_sym_2528 x n) (x 0) ^ 2) := by
    refine ⟨aux_sym_2804 (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.dist_le_lem_238 n (y := 0) fun i _ => (dist_comm _ _).trans (h.aux_sym_4301 i)
    linarith [sq_nonneg (dist 0 (aux_sym_2528 x n))]
  have aux_sym_3169 := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at aux_sym_3169 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := aux_sym_3169 (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem AuxNs881.aux_lem_30106 (h : AuxNs881 x) : ∃ p, AuxNs2536 x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.aux_lem_15792
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.dist_eq_lem_69 hn
  · have aux_sym_5624 : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (aux_sym_5624.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.dist_finset_le_lem_13 n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem AuxNs2536.eq_of_eventually_filter_lem_12 {p y : X} (hp : AuxNs2536 x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [aux_sym_10020 X] [AuxNs355 X] in
private theorem AuxNs2536.aux_decl_66 {p : X} (hp : AuxNs2536 x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.eq_of_eventually_filter_lem_12 ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem eventually_filter_eq_lem_29 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [AuxNs355 X] in
private theorem AuxNs2536.dist_le_of_eventually_filter_lem_4 {p y : X} (hp : AuxNs2536 x p) (h : AuxNs881 x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist_eq_lem_46 hf hx (hj f hf hs hx)).le

private theorem AuxNs2536.dist_le_lem_311 {p : X} (hp : AuxNs2536 x p) (h : AuxNs881 x) (n : ℕ) :
    dist (auxDef_12919 x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_le_lem_186 n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.dist_le_of_eventually_filter_lem_4 h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [aux_eq_lem_12222 hf]
  refine dist_le_lem_25 i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem AuxNs2536.tendsto_nhds_lem_8 {p : X} (hp : AuxNs2536 x p) (h : AuxNs881 x) : Tendsto (auxDef_12919 x) atTop (𝓝 p) := by
  have aux_sym_10202 : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.dist_le_lem_311 h n)) aux_sym_10202)

private theorem AuxNs881.aux_lem_8263 (h : AuxNs881 x) : AuxNs2536 x (aux_decl_19 x) := by
  obtain ⟨p, hp⟩ := h.aux_lem_30106
  rwa [aux_decl_19, (hp.tendsto_nhds_lem_8 h).limUnder_eq]

theorem AuxNs881.dist_le_lem_311 (h : AuxNs881 x) (n : ℕ) :
    dist (auxDef_12919 x n) (aux_decl_19 x) ^ 2 ≤ dist (x 0) (aux_decl_19 x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.aux_lem_8263.dist_le_lem_311 h n
theorem AuxNs881.tendsto_nhds_lem_8 (h : AuxNs881 x) : Tendsto (auxDef_12919 x) atTop (𝓝 (aux_decl_19 x)) := h.aux_lem_8263.tendsto_nhds_lem_8 h
theorem AuxNs881.eq_of_eventually_filter_lem (h : AuxNs881 x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (aux_decl_19 x) = aux_decl_19 x := h.aux_lem_8263.aux_decl_66 hf hx
theorem AuxNs881.aux_eq_lem_2894 (h : AuxNs881 x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (aux_decl_19 x) = aux_decl_19 x :=
  h.eq_of_eventually_filter_lem hf ((eventually_filter_eq_lem_29 i j).mono fun n hn => by rw [hx, hn])
theorem AuxNs881.aux_eq_lem_7410 (h : AuxNs881 x) (i : ℕ) : aux_sym_6129 (x i) (aux_decl_19 x) = aux_sym_2804 (aux_decl_19 x) ^ 2 := by
  have aux_sym_7026 : ∀ t : ℝ≥0, dist (t • aux_decl_19 x) (aux_decl_19 x) ^ 2 + dist (aux_decl_19 x) (x i) ^ 2 ≤ dist (t • aux_decl_19 x) (x i) ^ 2 := fun t =>
    h.aux_lem_8263.dist_le_of_eventually_filter_lem_4 h (.of_forall fun j f hf hs hx => by rw [hs, h.aux_eq_lem_2894 hf hx])
  have h₀ := aux_sym_7026 0
  have h₂ := aux_sym_7026 2
  simp only [dist_lem, aux_eq_lem_14871, aux_sym_1725, aux_sym_2604, aux_sym_876 (aux_decl_19 x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem AuxNs881.dist_eq_lem_56 (h : AuxNs881 x) (i : ℕ) : dist (x i) (aux_decl_19 x) ^ 2 = aux_sym_2804 (x 0) ^ 2 - aux_sym_2804 (aux_decl_19 x) ^ 2 := by
  rw [dist_lem, h.aux_eq_lem_7410, h.aux_sym_4301]; ring
theorem AuxNs881.aux_le_lem_4744 (h : AuxNs881 x) : aux_sym_2804 (aux_decl_19 x) ≤ aux_sym_2804 (x 0) :=
  le_of_sq_le_sq (by linarith [h.dist_eq_lem_56 0, sq_nonneg (dist (x 0) (aux_decl_19 x))]) (aux_sym_6881 _)
theorem AuxNs881.mem_of_eventually_filter_lem (h : AuxNs881 x) {C : Set X} (hC : AuxNs2133 C) (hx : ∀ᶠ i in atTop, x i ∈ C) : aux_decl_19 x ∈ C := by
  have : proj C (aux_decl_19 x) = aux_decl_19 x := by
    refine h.aux_lem_8263.eq_of_eventually_filter_lem_12 (hx.mono fun i hi => ?_)
    have := (aux_lem_19695 hC).dist_le_mul (aux_decl_19 x) (x i)
    rwa [aux_eq_lem_16652 hC hi, NNReal.coe_one, one_mul, h.aux_lem_8263.dist_eq] at this
  exact this ▸ aux_sym_5184 hC _
theorem aux_le_lem_5643 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ aux_sym_6129 z ξ) : AuxNs2133 {z | t ≤ aux_sym_6129 z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_lem_125.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := aux_lem_5031 ξ y z s hs
  simp only [Set.mem_ofPred_eq, aux_sym_876 _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem AuxNs881.le_of_eventually_filter_lem_16 (h : AuxNs881 x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ aux_sym_6129 (x i) ξ) : t ≤ aux_sym_6129 (aux_decl_19 x) ξ :=
  h.mem_of_eventually_filter_lem (aux_le_lem_5643 (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem AuxNs881.aux_eq_lem_12354 (h : AuxNs881 x) (ι : ℕ ↪ ℕ) : AuxNs881 (x ∘ ι) ∧ aux_decl_19 (x ∘ ι) = aux_decl_19 x := by
  have h' : AuxNs881 (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (aux_decl_19 (x ∘ ι)) (x i) = dist (aux_decl_19 (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist_eq_lem_46 hf hx (h'.eq_of_eventually_filter_lem hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (eventually_filter_eq_lem_29 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.aux_lem_8263.eq_of_eventually_filter_lem_12 (.of_forall fun i => ?_)⟩
  have := h'.aux_lem_8263.var (aux_decl_19 x) _ (.of_forall fun k => (h.aux_lem_8263.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem AuxNs881.aux_eq_lem_5912 (h : AuxNs881 x) {f : X → Y} (hf : Isometry f) : f (aux_decl_19 x) = aux_decl_19 (f ∘ x) := by
  have lim : Tendsto (auxDef_12919 (f ∘ x)) atTop (𝓝 (f (aux_decl_19 x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto_nhds_lem_8).congr fun n => aux_eq_lem_12222 hf x n
  exact lim.limUnder_eq.symm
theorem aux_le_lem_6727 {ξ : X} {C t : ℝ} (h : ∀ n, aux_sym_2804 (auxDef_2712 x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ aux_sym_6129 (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * aux_sym_2804 ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have aux_sym_7269 : C * aux_sym_2804 ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ aux_sym_2804 (auxDef_2712 x n) * aux_sym_2804 ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((finset_sum_le_lem_106 x n ξ).trans ((le_abs_self _).trans (aux_le_lem_2748 _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (aux_sym_2804 ξ))
  nlinarith [mul_lt_mul_of_pos_left aux_sym_7269 n0]

private theorem AuxNs881.eq_of_nnreal_lem_167 (h : AuxNs881 x) (r : ℝ≥0) :
    AuxNs881 (fun i => r • aux_decl_19 x ⊞₂ x i) ∧ aux_decl_19 (fun i => r • aux_decl_19 x ⊞₂ x i) = (r + 1) • aux_decl_19 x := by
  have h' : AuxNs881 fun i => r • aux_decl_19 x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [eq_of_dist_nnreal_lem_2 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.aux_eq_lem_2894 hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = aux_decl_19 fun i => r • aux_decl_19 x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← aux_sym_2792, one_smul]
  have aux_sym_3679 : ∀ i, dist q (r • aux_decl_19 x ⊞₂ x i) ≤ dist (aux_decl_19 x) (x 0) := fun i => by
    have := h'.aux_lem_8263.var ((r + 1) • aux_decl_19 x) (dist (aux_decl_19 x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.aux_lem_8263.dist_eq k] using dist_lem_19 (r • aux_decl_19 x) (aux_decl_19 x) (r • aux_decl_19 x) (x k))
    rw [← h'.aux_lem_8263.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = aux_decl_19 x := by
    refine h.aux_lem_8263.eq_of_eventually_filter_lem_12 (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := dist_lem_19 (r • aux_decl_19 x) (x i) (r • x i) (x i)
    rw [dist_self, aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_lem_8263.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • aux_decl_19 x ⊞₂ x i) ((r + 1) • x i)
    rw [← aux_sym_10020.dist_eq_of_nnreal_lem, smul_inv_smul₀ ne]
    push_cast
    linarith [aux_sym_3679 i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem eq_of_nnreal_lem_460 (b y : X) (r : ℝ≥0) : aux_sym_6129 b (r • b ⊞₂ y) = r * aux_sym_2804 b ^ 2 + aux_sym_6129 b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : aux_sym_6129 (r • b) (r • b ⊞₂ y) = aux_sym_2804 (r • b) ^ 2 + aux_sym_6129 (r • b) y := by
    rw [aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127]; ring
  rw [aux_sym_1725, aux_sym_1725, aux_eq_lem_14871] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem AuxNs881.dist_le_of_eventually_filter_lem_2 (h : AuxNs881 x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    aux_sym_2804 (x n) ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 y (aux_decl_19 x) ≤ dist (r • aux_decl_19 x ⊞₂ x n) (r • aux_decl_19 x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.eq_of_nnreal_lem_167 r
  have le : aux_sym_6129 (r • aux_decl_19 x ⊞₂ x n) (r • aux_decl_19 x ⊞₂ y) ≤ aux_sym_6129 ((r + 1) • aux_decl_19 x) (r • aux_decl_19 x ⊞₂ y) := by
    refine e ▸ h'.le_of_eventually_filter_lem_16 (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • aux_decl_19 x ⊞₂ z) = r • aux_decl_19 x ⊞₂ f z := fun z => by
      rw [eq_of_dist_nnreal_lem_2 hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.aux_eq_lem_2894 hf hx]
    rw [← aux_eq_lem_12199 hf (eq_zero_of_nnreal_lem_36 hs) (r • aux_decl_19 x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [aux_sym_1725, eq_of_nnreal_lem_460] at le
  rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_1725, aux_sym_1725, aux_eq_lem_14871, aux_sym_876 _ (x n), h.aux_eq_lem_7410, aux_sym_876 y]
  push_cast at le
  linarith

omit [aux_sym_10020 X] [aux_sym_10020 Y] in
private theorem dist_le_lem_290 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist_eq_lem_81 u v aux_sym_8482] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist_eq_lem_7 u v aux_sym_8482] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := dist_le_lem_113 (c u) (c v) (c (aux_sym_3431 u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section aux_sym_5591
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : aux_sym_5591 n n' y) (hz : aux_sym_5591 n n' z)
include o hy
private theorem of_nnreal_lem_161 (a : ℝ≥0) : aux_sym_5591 n n' (y ⊞₂ a • n) := hy.box o ((aux_lem_7677 o).smul a)
private theorem eq_of_nnreal_lem_496 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (aux_sym_7494 _ _).trans o
  rw [← (aux_sym_5591.eq_of_nnreal_lem_505 o' (of_nnreal_lem_161 o hy a).symm a t).1, aux_sym_5591.aux_lem_114 (aux_lem_20007 o a) (hy.aux_lem_238 a)]
include hz
private theorem eq_of_nnreal_lem_234 (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← aux_sym_5591.aux_lem_58 (aux_lem_20007 o t) ((of_nnreal_lem_161 o hy a).aux_lem_238 t) (hz.aux_lem_238 t), aux_sym_7494 _ z,
    ← aux_sym_5591.aux_lem_58 (aux_lem_20007 o a) (hz.aux_lem_238 a) (hy.aux_lem_238 a), aux_sym_7494 z, (aux_sym_5591.eq_of_nnreal_lem_505 o (hy.box o hz) a t).1]
end aux_sym_5591

private structure AuxNs410 (c : X → Y) (b : X) (b' : Y) : Prop where
  aux_sym_10973 : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  aux_sym_4301 : ∀ y, aux_sym_2804 (c y) = aux_sym_2804 y
  aux_sym_2786 : c b ⊞₂ b' = 0
  par : ∀ y, aux_sym_5591 (c b) b' (c y)
  aux_sym_4277 : ∀ y, aux_sym_6129 (c y) (c b) = aux_sym_6129 y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace AuxNs410
variable {c : X → Y} {b : X} {b' : Y}
private theorem aux_sym_1109 (hc : AuxNs410 c b b') : b' ⊞₂ c b = 0 := (aux_sym_7494 _ _).trans hc.aux_sym_2786
private theorem eq_of_nnreal_lem_119 (hc : AuxNs410 c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [eq_of_dist_nnreal_lem_2 hc.aux_sym_10973 hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, hc.aux_sym_4301, hc.aux_sym_4301, hc.smul, eq_of_nnreal_lem_359,
    eq_of_nnreal_lem_359, hc.aux_sym_4277]
private theorem tendsto_nhds_lem_123 (hc : AuxNs410 c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := dist_le_lem_290 hc.aux_sym_10973 (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.eq_of_nnreal_lem_119, hc.eq_of_nnreal_lem_119, aux_sym_5591.dist_lem_19 (aux_lem_20007 hc.aux_sym_2786 r) ((hc.par y).aux_lem_238 r) ((hc.par z).aux_lem_238 r)]
    at this
  rw [← eq_of_nnreal_lem_234 hc.aux_sym_2786 (hc.par y) (hc.par z), aux_sym_7494 _ y, aux_sym_7494 _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, aux_sym_10020.dist_eq_of_nnreal_lem, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem nnreal_eq_lem_63 (hc : AuxNs410 c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (aux_sym_6589 : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := aux_sym_10020.box) continuous_lem_69 hu aux_sym_6589 ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_nhds_lem_123 y z))
    rw [eq_of_nnreal_lem_234 hc.aux_sym_1109 (hc.par y).symm (hc.par z).symm,
      ← eq_of_nnreal_lem_496 hc.aux_sym_2786 ((hc.par y).box hc.aux_sym_2786 (hc.par z)) (r + r)]
    exact (dist_lem_19 _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end AuxNs410

private theorem AuxNs881.aux_le_lem_5952 (h : AuxNs881 x) {c : X → Y} {b' : Y} (hc : AuxNs410 c (aux_decl_19 x) b') (n : ℕ) :
    aux_sym_6129 (auxDef_2712 (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (aux_decl_19 x) = aux_decl_19 x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have aux_sym_7026 : ∀ r : ℝ≥0, r • aux_decl_19 x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [eq_of_dist_nnreal_lem_2 hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, auxDef_2712 (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, aux_sym_7026 0, 0, by rw [hc.smul]; simp [auxDef_2712]⟩
    | succ m ih =>
      exact hc.nnreal_eq_lem_63 aux_sym_7026 box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | aux_sym_6129 w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuous_lem_125.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : aux_sym_2804 (x n) ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 y (aux_decl_19 x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.dist_le_of_eventually_filter_lem_2 ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.aux_eq_lem_2894 hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : aux_sym_5591 b' (c (aux_decl_19 x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.aux_sym_1109 (aux_lem_7677 hc.aux_sym_1109)
  have level : aux_sym_6129 (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [aux_sym_5591, hc.aux_sym_4277, h.aux_eq_lem_7410] at h₁
    rw [aux_sym_876, aux_sym_5591.aux_eq_lem_12972 hc.aux_sym_1109 (hc.par _).symm (aux_lem_7677 hc.aux_sym_1109), aux_sym_2604, (dist_eq_lem_16 hc.aux_sym_2786).1, hc.aux_sym_4301,
      aux_sym_876]
    linarith
  have h₂ := hc.par y
  rw [aux_sym_5591, hc.aux_sym_4277] at h₂
  rw [dist_lem, hc.aux_sym_4301, hc.aux_sym_4301, aux_sym_876 (c _)] at var
  rw [Set.mem_ofPred_eq, aux_sym_876, aux_sym_5591.aux_lem_27896 (aux_lem_20007 hc.aux_sym_1109 t) ((hc.par y).symm.aux_lem_238 t) (next.aux_lem_238 t),
    eq_of_nnreal_lem_359, level, aux_sym_876, aux_sym_5591.aux_lem_27896 hc.aux_sym_1109 (hc.par _).symm (hc.par y).symm]
  linarith

private theorem AuxNs881.dist_le_lem_340 (h : AuxNs881 x) {c : X → Y} {b' : Y} (hc : AuxNs410 c (aux_decl_19 x) b') (n : ℕ) :
    aux_sym_2804 (auxDef_2712 (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (aux_decl_19 x) ^ 2 := by
  induction n with
  | zero => simp [auxDef_2712]
  | succ n ih =>
    have one : aux_sym_2804 (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (aux_decl_19 x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [aux_sym_5591, hc.aux_sym_4277, h.aux_eq_lem_7410] at h₁
      rw [aux_eq_lem_15214, (dist_eq_lem_16 hc.aux_sym_2786).1, hc.aux_sym_4301, hc.aux_sym_4301, h.aux_sym_4301, h.dist_eq_lem_56]
      linarith
    rw [auxDef_2712, aux_eq_lem_15214, one]
    push_cast
    linarith [h.aux_le_lem_5952 hc n]
end Cone
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}
theorem aux_lem_22179 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') : AuxNs2133 {z | aux_sym_6440.AuxNs5301 n n' z} := by
  simpa only [h.aux_sym_6701, aux_sym_5591] using aux_lem_3139 h
theorem aux_le_lem_4333 (u : M.F) : AuxNs2133 {z | 0 ≤ aux_sym_6129 z u} := aux_le_lem_5643 ⟨0, (aux_eq_zero_lem_1076 u).ge⟩
theorem AuxNs881.dist_le_lem_219 {H : ℕ → M.F} (h : AuxNs881 H) {c : aux_sym_3844.AuxStruct334 M N} {b' : N.F} (hc : aux_sym_3844.AuxNs2751 c (aux_decl_19 H) b')
    (n : ℕ) : aux_sym_2804 (auxDef_2712 (fun i => c.aux_sym_4638 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (aux_decl_19 H) ^ 2 :=
  h.dist_le_lem_340 ⟨aux_lem_23895 c, eq_of_nnreal_lem_454 c, aux_eq_lem_5348 c, hc.aux_sym_2786, fun y => (hc.aux_sym_2786.aux_sym_6701 _).1 (hc.aux_sym_10934 y),
    hc.aux_sym_4277, hc.dist_eq⟩ n

end aux_sym_4249.aux_sym_1256
