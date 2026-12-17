import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs16

open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 Complex

private theorem exp_ne_zero_of_complex_finset_lem (S : Finset (ℕ × ℂ))
    (hS : ∀ p ∈ S, p.2 ≠ 0 ∧ (p.1 = 0 → p.2.re ≠ 0)) :
    ∃ ω : ℝ, ∀ p ∈ S, (exp (p.1 * ω * I) * p.2).re ≠ 0 := by
  have key : ∀ (x : ℝ) (δ : ℂ), (exp (x * I) * δ).re = ‖δ‖ * Real.cos (x + arg δ) := by
    intro x δ
    rw [Real.cos_add, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    nth_rewrite 1 [← norm_mul_cos_arg δ]
    nth_rewrite 1 [← norm_mul_sin_arg δ]
    ring
  let B : Set ℝ := ⋃ p ∈ S, ⋃ (_ : p.1 ≠ 0),
    Set.range (fun k : ℤ => ((2 * k + 1) * Real.pi / 2 - arg p.2) / p.1)
  have hB : B.Countable := by
    refine (S.countable_toSet).biUnion fun p _ => ?_
    exact Set.countable_iUnion fun _ => Set.countable_range _
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ B := by
    by_contra h
    exact Cardinal.not_countable_real (hB.mono fun x _ => by_contra fun hx => h ⟨x, hx⟩)
  refine ⟨ω, fun p hp => ?_⟩
  have h1 : exp (p.1 * ω * I) * p.2 = exp (((p.1 * ω : ℝ)) * I) * p.2 := by push_cast; ring_nf
  rw [h1, key]
  by_cases hn : p.1 = 0
  · rw [hn]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [norm_mul_cos_arg]
    exact (hS p hp).2 hn
  · intro h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact (hS p hp).1 (norm_eq_zero.1 h)
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
      apply hω
      simp only [B, Set.mem_iUnion, Set.mem_range]
      refine ⟨p, hp, hn, k, ?_⟩
      have : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp
      linarith


variable {d : ℕ}

private def aux_sym_3118 (y : ℂ → Fin d → ℂ) (n : ℕ) : ℂ → Fin d → ℂ := (Function.swap dslope (0 : ℂ))^[n] y

private lemma eq_of_complex_lem_916 (y : ℂ → Fin d → ℂ) (n : ℕ) : aux_sym_3118 y (n + 1) = dslope (aux_sym_3118 y n) 0 := by
  simp only [aux_sym_3118, Function.iterate_succ_apply']

private lemma eq_of_complex_lem_773 (y : ℂ → Fin d → ℂ) (n : ℕ) (s : ℂ) :
    aux_sym_3118 y n s = aux_sym_3118 y n 0 + s • aux_sym_3118 y (n + 1) s := by
  have h := sub_smul_dslope (aux_sym_3118 y n) 0 s
  rw [sub_zero] at h
  rw [eq_of_complex_lem_916, h]
  abel

private def aux_decl_56 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) : Fin d → ℂ :=
  ∑ n ∈ Finset.range l, s ^ n • aux_sym_3118 y n 0

private lemma eq_of_complex_lem_537 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) :
    aux_decl_56 y (l + 1) s = aux_decl_56 y l s + s ^ l • aux_sym_3118 y l 0 := by
  simp only [aux_decl_56, Finset.sum_range_succ]

private lemma finset_sum_eq_of_complex_lem_7 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) (i : Fin d) :
    aux_decl_56 y l s i = ∑ n ∈ Finset.range l, s ^ n * aux_sym_3118 y n 0 i := by
  simp [aux_decl_56, Finset.sum_apply]

private lemma eq_of_complex_lem_668 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) (i j : Fin d)
    (h : ∀ n < l, aux_sym_3118 y n 0 i = aux_sym_3118 y n 0 j) : aux_decl_56 y l s i = aux_decl_56 y l s j := by
  rw [finset_sum_eq_of_complex_lem_7, finset_sum_eq_of_complex_lem_7]
  exact Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_range.1 hn)]

private lemma eq_of_complex_lem_797 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) : y s = aux_decl_56 y l s + s ^ l • aux_sym_3118 y l s := by
  induction l with
  | zero => simp [aux_decl_56, aux_sym_3118]
  | succ l ih =>
    rw [ih, eq_of_complex_lem_773 y l s, eq_of_complex_lem_537, smul_add, pow_succ, mul_smul]
    abel

private def aux_decl_240 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) : ℕ → ℝ → Fin d → ℂ
  | 0 => fun θ => y (circleMap 0 r (ω + m * θ))
  | l + 1 => fun θ => aux_decl_56 y (l + 1) (circleMap 0 r ω) +
      exp (-(m * θ * I)) • (aux_decl_240 y r ω m l θ - aux_decl_56 y (l + 1) (circleMap 0 r ω))

private lemma exp_eq_lem_15 (r ω θ : ℝ) (m : ℕ) :
    exp (-(m * θ * I)) * circleMap 0 r (ω + m * θ) = circleMap 0 r ω := by
  rw [circleMap_zero, circleMap_zero]
  push_cast
  rw [show ((ω : ℂ) + m * θ) * I = ω * I + m * θ * I by ring, Complex.exp_add,
    show exp (-(↑m * ↑θ * I)) * (↑r * (exp (↑ω * I) * exp (↑m * ↑θ * I))) =
      ↑r * exp (↑ω * I) * (exp (-(↑m * ↑θ * I)) * exp (↑m * ↑θ * I)) by ring,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma eq_of_complex_lem_1070 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) (l : ℕ) (θ : ℝ) :
    aux_decl_240 y r ω m l θ = aux_decl_56 y l (circleMap 0 r ω) +
      circleMap 0 r ω ^ l • aux_sym_3118 y l (circleMap 0 r (ω + m * θ)) := by
  induction l with
  | zero => simp [aux_decl_240, aux_decl_56, aux_sym_3118]
  | succ l ih =>
    have hs := exp_eq_lem_15 r ω θ m
    set s₀ := circleMap 0 r ω
    set s := circleMap 0 r (ω + m * θ)
    have h1 : aux_decl_240 y r ω m l θ - aux_decl_56 y (l + 1) s₀ = s₀ ^ l • (s • aux_sym_3118 y (l + 1) s) := by
      rw [ih, eq_of_complex_lem_537, eq_of_complex_lem_773 y l s, smul_add]
      abel
    change aux_decl_56 y (l + 1) s₀ + exp (-(m * θ * I)) • (aux_decl_240 y r ω m l θ - aux_decl_56 y (l + 1) s₀) = _
    rw [h1, smul_smul, smul_smul]
    congr 2
    rw [← hs]
    ring

private lemma of_complex_lem_512 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) (l : ℕ) (θ : ℝ) :
    aux_decl_240 y r ω m l θ - aux_decl_56 y (l + 1) (circleMap 0 r ω) =
      (circleMap 0 r ω ^ l * circleMap 0 r (ω + m * θ)) • aux_sym_3118 y (l + 1) (circleMap 0 r (ω + m * θ)) := by
  rw [eq_of_complex_lem_1070, eq_of_complex_lem_537, eq_of_complex_lem_773 y l (circleMap 0 r (ω + m * θ)), smul_add, mul_smul]
  abel

private lemma complex_eventually_eq_lem {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : ℂ, ‖s‖ = r → P s := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr s hs
  refine hP ?_ ?_
  · rw [dist_zero_right, hs]; exact hr.2
  · intro h0
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hs
    exact (ne_of_lt hr.1) hs

private lemma eventually_nhds_of_complex_lem_9 (y : ℂ → Fin d → ℂ) (ω B : ℝ) (hB0 : 0 ≤ B) (l n₀ : ℕ) (i j : Fin d)
  (hn₀ : n₀ < l) (aux_sym_2099 : ∀ n < n₀, aux_sym_3118 y n 0 i = aux_sym_3118 y n 0 j)
  (hκ : (exp (n₀ * ω * I) * (aux_sym_3118 y n₀ 0 i - aux_sym_3118 y n₀ 0 j)).re ≠ 0) :
  ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * B * r ^ l <
    |(aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j).re| := by
  set δ := aux_sym_3118 y n₀ 0 i - aux_sym_3118 y n₀ 0 j with hδ
  set κ := |(exp (n₀ * ω * I) * δ).re| with h_step_27772
  have h_step_18868 : 0 < κ := abs_pos.2 hκ
  set C := ∑ n ∈ Finset.range l, ‖aux_sym_3118 y n 0 i - aux_sym_3118 y n 0 j‖ with hC
  have aux_sym_9176 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_step_55469 : (0 : ℝ) < min 1 (κ / (C + 2 * B + 1)) := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT h_step_55469] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have h_step_39528 : r < 1 := lt_of_lt_of_le hr1 (min_le_left _ _)
  have aux_sym_4352 : r * (C + 2 * B + 1) < κ := by
    have h := lt_of_lt_of_le hr1 (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at h
  have h_step_15478 : aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j =
      circleMap 0 r ω ^ n₀ * δ + ∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (aux_sym_3118 y n 0 i - aux_sym_3118 y n 0 j) := by
    rw [finset_sum_eq_of_complex_lem_7, finset_sum_eq_of_complex_lem_7, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hn₀)]
    simp only [mul_sub, hδ]
  have h_step_7688 : circleMap 0 r ω ^ n₀ * δ = ((r ^ n₀ : ℝ) : ℂ) * (exp (n₀ * ω * I) * δ) := by
    rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul, show (n₀ : ℂ) * (↑ω * I) = ↑n₀ * ↑ω * I by ring]
    push_cast
    ring
  have h_step_12352 : ‖∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (aux_sym_3118 y n 0 i - aux_sym_3118 y n 0 j)‖ ≤ r ^ (n₀ + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    rw [hC, Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity)
    rw [Finset.mem_erase] at hn
    rcases lt_or_gt_of_ne hn.1 with h | h
    · simp [aux_sym_2099 n h]
    · rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le h_step_39528.le h) (norm_nonneg _)
  have hpos : 0 < r ^ n₀ := pow_pos hr0 _
  have h_step_32379 : r ^ l ≤ r ^ (n₀ + 1) := pow_le_pow_of_le_one hr0.le h_step_39528.le hn₀
  rw [h_step_15478, add_re, h_step_7688, re_ofReal_mul]
  set X := r ^ n₀ * (exp (↑n₀ * ↑ω * I) * δ).re with hX
  set Y := (∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (aux_sym_3118 y n 0 i - aux_sym_3118 y n 0 j)).re with hY
  have h_step_40419 : |X| = r ^ n₀ * κ := by rw [hX, abs_mul, abs_of_pos hpos]
  have h_step_32436 : |Y| ≤ r ^ (n₀ + 1) * C := (abs_re_le_norm _).trans h_step_12352
  have h3 : |X| ≤ |X + Y| + |Y| := by simpa using abs_sub (X + Y) Y
  have hA : 2 * B * r ^ l ≤ 2 * B * r ^ (n₀ + 1) := mul_le_mul_of_nonneg_left h_step_32379 (by positivity)
  have hk : 0 < κ - r * (C + 2 * B) := by nlinarith
  have aux_sym_8200 := mul_pos hpos hk
  rw [pow_succ] at h_step_32436 hA
  nlinarith

private lemma complex_continuous_le_of_finset_lem (y : ℂ → Fin d → ℂ) (r ω B : ℝ) (L : ℕ) (hL : 0 < L) (hr0 : 0 < r) (hB0 : 0 ≤ B)
    (hr : ∀ s : ℂ, ‖s‖ = r → Function.Injective (y s) ∧
      (∀ n ∈ Finset.range (L + 2), ‖aux_sym_3118 y n s‖ ≤ B) ∧ ContinuousAt y s)
    (he : ∀ l ∈ Finset.range (L + 2), ∀ i j, (∃ n < l, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j) →
      2 * B * r ^ l < |(aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j).re|)
    (hN : ∀ i j, i ≠ j → ∃ n < L + 1, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j) :
    ∃ (H : ℕ → Fin d → ℂ) (ρ : ℕ → Fin d → ℝ),
      0 < L ∧ H 1 = y 0 ∧ Function.Injective (H (L + 1)) ∧
      ∀ m : ℕ, ∃ Y : ℕ → ℝ → Fin d → ℂ, (∀ θ, Y 0 θ = y (circleMap 0 r (ω + m * θ))) ∧
        (∀ l θ, Y (l + 1) θ = H (l + 1) + exp (-(m * θ * I)) • (Y l θ - H (l + 1))) ∧
        (∀ l, Continuous (Y l)) ∧ (∀ l, Function.Periodic (Y l) (2 * Real.pi)) ∧
        ∀ l ≤ L, ∀ θ, Function.Injective (Y l θ) ∧ ∀ i, ‖Y l θ i - H (l + 1) i‖ ≤ ρ l i ∧
          ∀ j, H (l + 1) i ≠ H (l + 1) j → (H (l + 1) i).re + ρ l i < (H (l + 1) j).re - ρ l j ∨
            (H (l + 1) j).re + ρ l j < (H (l + 1) i).re - ρ l i := by
  have h_step_55481 : ‖circleMap 0 r ω‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
  have h_step_19457 : circleMap 0 r ω ≠ 0 := fun h => by rw [h, norm_zero] at h_step_55481; exact (ne_of_lt hr0) h_step_55481
  have hdiff : ∀ l < L + 2, ∀ i j, aux_decl_56 y l (circleMap 0 r ω) i ≠ aux_decl_56 y l (circleMap 0 r ω) j →
      2 * B * r ^ l < |(aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j).re| := by
    intro l hl i j aux_sym_8036
    refine he l (Finset.mem_range.2 hl) i j ?_
    by_contra h
    push Not at h
    exact aux_sym_8036 (eq_of_complex_lem_668 y l _ i j h)
  refine ⟨fun l => aux_decl_56 y l (circleMap 0 r ω), fun l _ => B * r ^ (l + 1), hL, ?_, ?_,
    fun m => ⟨aux_decl_240 y r ω m, fun θ => rfl, fun l θ => rfl, ?_, ?_, ?_⟩⟩
  · funext i
    simp [aux_decl_56, aux_sym_3118]
  · intro i j hij
    simp only at hij
    by_contra aux_sym_8036
    obtain ⟨n, hn, hne'⟩ := hN i j aux_sym_8036
    have h2 := he (L + 1) (Finset.mem_range.2 (by omega)) i j ⟨n, hn, hne'⟩
    rw [hij, sub_self, zero_re, abs_zero] at h2
    have : 0 ≤ 2 * B * r ^ (L + 1) := by positivity
    linarith
  · intro l
    induction l with
    | zero =>
      rw [continuous_iff_continuousAt]
      intro θ
      have hc : Continuous fun θ : ℝ => circleMap 0 r (ω + m * θ) :=
        (continuous_circleMap 0 r).comp (continuous_const.add (continuous_const.mul continuous_id))
      exact ((hr _ (by rw [norm_circleMap_zero, abs_of_pos hr0])).2.2).comp hc.continuousAt
    | succ l ih =>
      show Continuous fun θ : ℝ => aux_decl_56 y (l + 1) (circleMap 0 r ω) +
        exp (-(m * θ * I)) • (aux_decl_240 y r ω m l θ - aux_decl_56 y (l + 1) (circleMap 0 r ω))
      fun_prop
  · intro l
    induction l with
    | zero =>
      intro θ
      show y (circleMap 0 r (ω + m * (θ + 2 * Real.pi))) = y (circleMap 0 r (ω + m * θ))
      rw [show ω + (m : ℝ) * (θ + 2 * Real.pi) = (ω + m * θ) + m * (2 * Real.pi) by ring,
        ((periodic_circleMap 0 r).nat_mul m) (ω + m * θ)]
    | succ l ih =>
      intro θ
      simp only [aux_decl_240]
      rw [ih θ]
      congr 2
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-m, by push_cast; ring⟩
  · intro l hl θ
    have hns : ‖circleMap 0 r (ω + m * θ)‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
    obtain ⟨h_step_14541, aux_sym_8090, -⟩ := hr _ hns
    have h_step_40667 : ∀ (c : ℂ) (v : Fin d → ℂ) (i : Fin d), ‖(c • v) i‖ ≤ ‖c‖ * ‖v‖ := fun c v i => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
    have aux_sym_7917 : ∀ i, ‖aux_decl_240 y r ω m l θ i - aux_decl_56 y (l + 1) (circleMap 0 r ω) i‖ ≤ B * r ^ (l + 1) := by
      intro i
      have h := congrFun (of_complex_lem_512 y r ω m l θ) i
      rw [Pi.sub_apply] at h
      rw [h]
      refine (h_step_40667 _ _ i).trans ?_
      rw [norm_mul, norm_pow, h_step_55481, hns, ← pow_succ, mul_comm B]
      exact mul_le_mul_of_nonneg_left (aux_sym_8090 (l + 1) (Finset.mem_range.2 (by omega))) (by positivity)
    have hbd' : ∀ i, ‖aux_decl_240 y r ω m l θ i - aux_decl_56 y l (circleMap 0 r ω) i‖ ≤ B * r ^ l := by
      intro i
      have h := congrFun (eq_of_complex_lem_1070 y r ω m l θ) i
      rw [Pi.add_apply] at h
      rw [h, add_sub_cancel_left]
      refine (h_step_40667 _ _ i).trans ?_
      rw [norm_pow, h_step_55481, mul_comm B]
      exact mul_le_mul_of_nonneg_left (aux_sym_8090 l (Finset.mem_range.2 (by omega))) (by positivity)
    refine ⟨?_, fun i => ⟨aux_sym_7917 i, fun j aux_sym_8036 => ?_⟩⟩
    · intro i j hij
      by_contra aux_sym_8036
      by_cases aux_sym_3246 : ∀ n < l, aux_sym_3118 y n 0 i = aux_sym_3118 y n 0 j
      · have aux_sym_4173 := eq_of_complex_lem_797 y l (circleMap 0 r (ω + m * θ))
        have hH := eq_of_complex_lem_668 y l (circleMap 0 r (ω + m * θ)) i j aux_sym_3246
        have h_step_8519 := eq_of_complex_lem_668 y l (circleMap 0 r ω) i j aux_sym_3246
        have h_step_15790 : aux_sym_3118 y l (circleMap 0 r (ω + m * θ)) i ≠ aux_sym_3118 y l (circleMap 0 r (ω + m * θ)) j := by
          intro hw'
          apply aux_sym_8036 (h_step_14541 _)
          rw [congrFun aux_sym_4173 i, congrFun aux_sym_4173 j]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH, hw']
        have hi := congrFun (eq_of_complex_lem_1070 y r ω m l θ) i
        have hj := congrFun (eq_of_complex_lem_1070 y r ω m l θ) j
        rw [hi, hj] at hij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_step_8519, add_right_inj] at hij
        exact h_step_15790 (mul_left_cancel₀ (pow_ne_zero _ h_step_19457) hij)
      · push Not at aux_sym_3246
        obtain ⟨n, hn, hne'⟩ := aux_sym_3246
        have h := he l (Finset.mem_range.2 (by omega)) i j ⟨n, hn, hne'⟩
        have hz : aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j =
            (aux_decl_240 y r ω m l θ j - aux_decl_56 y l (circleMap 0 r ω) j) -
              (aux_decl_240 y r ω m l θ i - aux_decl_56 y l (circleMap 0 r ω) i) := by rw [hij]; ring
        rw [hz] at h
        have h4 := (abs_re_le_norm _).trans (norm_sub_le
          (aux_decl_240 y r ω m l θ j - aux_decl_56 y l (circleMap 0 r ω) j) (aux_decl_240 y r ω m l θ i - aux_decl_56 y l (circleMap 0 r ω) i))
        have := hbd' i
        have := hbd' j
        linarith
    · have h := hdiff (l + 1) (by omega) i j aux_sym_8036
      rw [sub_re] at h
      rcases lt_abs.1 h with h | h
      · right; linarith
      · left; linarith

theorem aux_lem_16527 {d : ℕ} (y : ℂ → Fin d → ℂ) (hy : AnalyticAt ℂ y 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s))
    (aux_sym_8919 : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) :
    ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (L : ℕ) (H : ℕ → Fin d → ℂ) (ρ : ℕ → Fin d → ℝ),
      0 < L ∧ H 1 = y 0 ∧ Function.Injective (H (L + 1)) ∧
      ∀ m : ℕ, ∃ Y : ℕ → ℝ → Fin d → ℂ, (∀ θ, Y 0 θ = y (circleMap 0 r (ω + m * θ))) ∧
        (∀ l θ, Y (l + 1) θ = H (l + 1) + exp (-(m * θ * I)) • (Y l θ - H (l + 1))) ∧
        (∀ l, Continuous (Y l)) ∧ (∀ l, Function.Periodic (Y l) (2 * Real.pi)) ∧
        ∀ l ≤ L, ∀ θ, Function.Injective (Y l θ) ∧ ∀ i, ‖Y l θ i - H (l + 1) i‖ ≤ ρ l i ∧
          ∀ j, H (l + 1) i ≠ H (l + 1) j → (H (l + 1) i).re + ρ l i < (H (l + 1) j).re - ρ l j ∨
            (H (l + 1) j).re + ρ l j < (H (l + 1) i).re - ρ l i := by
  classical
  obtain ⟨p, hp⟩ := hy
  have hw : ∀ n, HasFPowerSeriesAt (aux_sym_3118 y n) (FormalMultilinearSeries.fslope^[n] p) 0 :=
    fun n => hp.has_fpower_series_iterate_dslope_fslope n
  have hcoeff : ∀ n, aux_sym_3118 y n 0 = p.coeff n := fun n => by
    rw [← (hw n).coeff_zero 1, ← FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  have hsep : ∀ i j, i ≠ j → ∃ n, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j := by
    intro i j hij
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h_step_42453 : ∀ᶠ z in 𝓝 (0 : ℂ), y z i = y z j := by
      filter_upwards [hp.eventually_hasSum] with z hz
      rw [zero_add] at hz
      have hzi := (Pi.hasSum.1 hz) i
      have h_step_281 := (Pi.hasSum.1 hz) j
      refine hzi.unique ?_
      convert h_step_281 using 1
      funext n
      simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Pi.smul_apply, ← hcoeff, aux_sym_3246 n]
    obtain ⟨z, aux_sym_10234, hz2⟩ := (hinj.and (nhdsWithin_le_nhds h_step_42453)).exists
    exact hij (aux_sym_10234 hz2)
  choose! N hN using hsep
  set L : ℕ := 1 + ∑ i, ∑ j, N i j with hL
  have h_step_10567 : ∀ i j, N i j < L + 1 := by
    intro i j
    have h1 : N i j ≤ ∑ j', N i j' :=
      Finset.single_le_sum (f := fun j' => N i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j', N i j' ≤ ∑ i', ∑ j', N i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j', N i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℂ), S = ((Finset.range (L + 2) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    (fun q : ℕ × Fin d × Fin d => (q.1, aux_sym_3118 y q.1 0 q.2.1 - aux_sym_3118 y q.1 0 q.2.2))).filter (fun q => q.2 ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ := exp_ne_zero_of_complex_finset_lem S (by
    intro q hq
    rw [hS, Finset.mem_filter, Finset.mem_image] at hq
    obtain ⟨⟨⟨n, i, j⟩, -, rfl⟩, aux_sym_8036⟩ := hq
    refine ⟨aux_sym_8036, fun h0 h_step_10447 => ?_⟩
    simp only at h0 h_step_10447 aux_sym_8036
    subst h0
    apply aux_sym_8036
    change (y 0 i - y 0 j).re = 0 at h_step_10447
    change y 0 i - y 0 j = 0
    rw [sub_re, sub_eq_zero] at h_step_10447
    rw [aux_sym_8919 i j h_step_10447, sub_self])
  have h_step_50922 : ∀ n < L + 2, ∀ i j, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j → (n, aux_sym_3118 y n 0 i - aux_sym_3118 y n 0 j) ∈ S := by
    intro n hn i j aux_sym_8036
    rw [hS, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(n, i, j), by simp [hn], rfl⟩, sub_ne_zero.2 aux_sym_8036⟩
  refine ⟨ω, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ n ∈ Finset.range (L + 2), (‖aux_sym_3118 y n 0‖ + 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun n _ => by positivity
  have hbound : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ n ∈ Finset.range (L + 2), ‖aux_sym_3118 y n s‖ ≤ B := by
    rw [Filter.eventually_all_finset]
    intro n hn
    filter_upwards [((hw n).continuousAt.norm).eventually (gt_mem_nhds (lt_add_one ‖aux_sym_3118 y n 0‖))] with s
      (hs : ‖aux_sym_3118 y n s‖ < ‖aux_sym_3118 y n 0‖ + 1)
    rw [hB]
    exact hs.le.trans (Finset.single_le_sum (f := fun n => ‖aux_sym_3118 y n 0‖ + 1) (fun _ _ => by positivity) hn)
  have hcont : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt y s := by
    filter_upwards [(hp.analyticAt).eventually_analyticAt] with s hs using hs.continuousAt
  have h_step_46513 := complex_eventually_eq_lem (hinj.and (nhdsWithin_le_nhds (hbound.and hcont)))
  have hest : ∀ l ∈ Finset.range (L + 2), ∀ i j, (∃ n < l, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * B * r ^ l <
        |(aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j).re| := by
    intro l hl i j hex
    have hn₀ := Nat.find_spec hex
    refine eventually_nhds_of_complex_lem_9 y ω B hB0 l (Nat.find hex) i j hn₀.1 (fun n hn => ?_) ?_
    · have h := Nat.find_min hex hn
      push Not at h
      exact h (hn.trans hn₀.1)
    · exact hω (Nat.find hex, aux_sym_3118 y (Nat.find hex) 0 i - aux_sym_3118 y (Nat.find hex) 0 j)
        (h_step_50922 _ (by have := Finset.mem_range.1 hl; omega) i j hn₀.2)
  have h_step_53060 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l ∈ Finset.range (L + 2), ∀ i j,
      (∃ n < l, aux_sym_3118 y n 0 i ≠ aux_sym_3118 y n 0 j) →
      2 * B * r ^ l < |(aux_decl_56 y l (circleMap 0 r ω) i - aux_decl_56 y l (circleMap 0 r ω) j).re| := by
    rw [Filter.eventually_all_finset]
    intro l hl
    simp only [Filter.eventually_all]
    intro i j h
    exact hest l hl i j h
  filter_upwards [h_step_46513, h_step_53060, self_mem_nhdsWithin] with r hr he hr0
  rw [Set.mem_Ioi] at hr0
  exact ⟨L, complex_continuous_le_of_finset_lem y r ω B L (by omega) hr0 hB0 hr he fun i j hij => ⟨N i j, h_step_10567 i j, hN i j hij⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs16
