import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs3586

open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Complex

private theorem core_arithmetic_ne_zero_lem_344 (S : Finset (ℕ × ℂ))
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

private def IsAbsExistsPred100 (y : ℂ → Fin d → ℂ) (n : ℕ) : ℂ → Fin d → ℂ := (Function.swap dslope (0 : ℂ))^[n] y

private lemma core_arithmetic_eq_lem_21112 (y : ℂ → Fin d → ℂ) (n : ℕ) : IsAbsExistsPred100 y (n + 1) = dslope (IsAbsExistsPred100 y n) 0 := by
  simp only [IsAbsExistsPred100, Function.iterate_succ_apply']

private lemma core_arithmetic_eq_lem_18224 (y : ℂ → Fin d → ℂ) (n : ℕ) (s : ℂ) :
    IsAbsExistsPred100 y n s = IsAbsExistsPred100 y n 0 + s • IsAbsExistsPred100 y (n + 1) s := by
  have h := sub_smul_dslope (IsAbsExistsPred100 y n) 0 s
  rw [sub_zero] at h
  rw [core_arithmetic_eq_lem_21112, h]
  abel

private def coreArithmeticDef_16 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) : Fin d → ℂ :=
  ∑ n ∈ Finset.range l, s ^ n • IsAbsExistsPred100 y n 0

private lemma core_arithmetic_eq_lem_12960 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) :
    coreArithmeticDef_16 y (l + 1) s = coreArithmeticDef_16 y l s + s ^ l • IsAbsExistsPred100 y l 0 := by
  simp only [coreArithmeticDef_16, Finset.sum_range_succ]

private lemma sum_mem_lem_1944 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) (i : Fin d) :
    coreArithmeticDef_16 y l s i = ∑ n ∈ Finset.range l, s ^ n * IsAbsExistsPred100 y n 0 i := by
  simp [coreArithmeticDef_16, Finset.sum_apply]

private lemma core_arithmetic_eq_lem_15900 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) (i j : Fin d)
    (h : ∀ n < l, IsAbsExistsPred100 y n 0 i = IsAbsExistsPred100 y n 0 j) : coreArithmeticDef_16 y l s i = coreArithmeticDef_16 y l s j := by
  rw [sum_mem_lem_1944, sum_mem_lem_1944]
  exact Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_range.1 hn)]

private lemma abs_eq_lem_1116 (y : ℂ → Fin d → ℂ) (l : ℕ) (s : ℂ) : y s = coreArithmeticDef_16 y l s + s ^ l • IsAbsExistsPred100 y l s := by
  induction l with
  | zero => simp [coreArithmeticDef_16, IsAbsExistsPred100]
  | succ l ih =>
    rw [ih, core_arithmetic_eq_lem_18224 y l s, core_arithmetic_eq_lem_12960, smul_add, pow_succ, mul_smul]
    abel

private def convexMeasureDef_32 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) : ℕ → ℝ → Fin d → ℂ
  | 0 => fun θ => y (circleMap 0 r (ω + m * θ))
  | l + 1 => fun θ => coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω) +
      exp (-(m * θ * I)) • (convexMeasureDef_32 y r ω m l θ - coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω))

private lemma core_arithmetic_eq_lem_3936 (r ω θ : ℝ) (m : ℕ) :
    exp (-(m * θ * I)) * circleMap 0 r (ω + m * θ) = circleMap 0 r ω := by
  rw [circleMap_zero, circleMap_zero]
  push_cast
  rw [show ((ω : ℂ) + m * θ) * I = ω * I + m * θ * I by ring, Complex.exp_add,
    show exp (-(↑m * ↑θ * I)) * (↑r * (exp (↑ω * I) * exp (↑m * ↑θ * I))) =
      ↑r * exp (↑ω * I) * (exp (-(↑m * ↑θ * I)) * exp (↑m * ↑θ * I)) by ring,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma core_arithmetic_eq_lem_24666 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) (l : ℕ) (θ : ℝ) :
    convexMeasureDef_32 y r ω m l θ = coreArithmeticDef_16 y l (circleMap 0 r ω) +
      circleMap 0 r ω ^ l • IsAbsExistsPred100 y l (circleMap 0 r (ω + m * θ)) := by
  induction l with
  | zero => simp [convexMeasureDef_32, coreArithmeticDef_16, IsAbsExistsPred100]
  | succ l ih =>
    have hs := core_arithmetic_eq_lem_3936 r ω θ m
    set s₀ := circleMap 0 r ω
    set s := circleMap 0 r (ω + m * θ)
    have h1 : convexMeasureDef_32 y r ω m l θ - coreArithmeticDef_16 y (l + 1) s₀ = s₀ ^ l • (s • IsAbsExistsPred100 y (l + 1) s) := by
      rw [ih, core_arithmetic_eq_lem_12960, core_arithmetic_eq_lem_18224 y l s, smul_add]
      abel
    change coreArithmeticDef_16 y (l + 1) s₀ + exp (-(m * θ * I)) • (convexMeasureDef_32 y r ω m l θ - coreArithmeticDef_16 y (l + 1) s₀) = _
    rw [h1, smul_smul, smul_smul]
    congr 2
    rw [← hs]
    ring

private lemma core_arithmetic_eq_lem_14666 (y : ℂ → Fin d → ℂ) (r ω : ℝ) (m : ℕ) (l : ℕ) (θ : ℝ) :
    convexMeasureDef_32 y r ω m l θ - coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω) =
      (circleMap 0 r ω ^ l * circleMap 0 r (ω + m * θ)) • IsAbsExistsPred100 y (l + 1) (circleMap 0 r (ω + m * θ)) := by
  rw [core_arithmetic_eq_lem_24666, core_arithmetic_eq_lem_12960, core_arithmetic_eq_lem_18224 y l (circleMap 0 r (ω + m * θ)), smul_add, mul_smul]
  abel

private lemma norm_eq_lem_62 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : ℂ, ‖s‖ = r → P s := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr s hs
  refine hP ?_ ?_
  · rw [dist_zero_right, hs]; exact hr.2
  · intro h0
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hs
    exact (ne_of_lt hr.1) hs

private lemma abs_eventually_lem_60 (y : ℂ → Fin d → ℂ) (ω B : ℝ) (hB0 : 0 ≤ B) (l n₀ : ℕ) (i j : Fin d)
  (hn₀ : n₀ < l) (artin_galois_exists_of_submodule_matrix_lem : ∀ n < n₀, IsAbsExistsPred100 y n 0 i = IsAbsExistsPred100 y n 0 j)
  (hκ : (exp (n₀ * ω * I) * (IsAbsExistsPred100 y n₀ 0 i - IsAbsExistsPred100 y n₀ 0 j)).re ≠ 0) :
  ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * B * r ^ l <
    |(coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j).re| := by
  set δ := IsAbsExistsPred100 y n₀ 0 i - IsAbsExistsPred100 y n₀ 0 j with hδ
  set κ := |(exp (n₀ * ω * I) * δ).re| with h_step_hyp_31482
  have h_le_hyp_5262 : 0 < κ := abs_pos.2 hκ
  set C := ∑ n ∈ Finset.range l, ‖IsAbsExistsPred100 y n 0 i - IsAbsExistsPred100 y n 0 j‖ with hC
  have val_fld_5594 : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_lt_hyp_2276 : (0 : ℝ) < min 1 (κ / (C + 2 * B + 1)) := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT h_lt_hyp_2276] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have h_le_hyp_11036 : r < 1 := lt_of_lt_of_le hr1 (min_le_left _ _)
  have norm_le_lem_480 : r * (C + 2 * B + 1) < κ := by
    have h := lt_of_lt_of_le hr1 (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at h
  have h_step_hyp_17550 : coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j =
      circleMap 0 r ω ^ n₀ * δ + ∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (IsAbsExistsPred100 y n 0 i - IsAbsExistsPred100 y n 0 j) := by
    rw [sum_mem_lem_1944, sum_mem_lem_1944, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hn₀)]
    simp only [mul_sub, hδ]
  have h_eq_hyp_1326 : circleMap 0 r ω ^ n₀ * δ = ((r ^ n₀ : ℝ) : ℂ) * (exp (n₀ * ω * I) * δ) := by
    rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul, show (n₀ : ℂ) * (↑ω * I) = ↑n₀ * ↑ω * I by ring]
    push_cast
    ring
  have h_prod_mem_hyp_4 : ‖∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (IsAbsExistsPred100 y n 0 i - IsAbsExistsPred100 y n 0 j)‖ ≤ r ^ (n₀ + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    rw [hC, Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity)
    rw [Finset.mem_erase] at hn
    rcases lt_or_gt_of_ne hn.1 with h | h
    · simp [artin_galois_exists_of_submodule_matrix_lem n h]
    · rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le h_le_hyp_11036.le h) (norm_nonneg _)
  have hpos : 0 < r ^ n₀ := pow_pos hr0 _
  have h_sum_eq_hyp_28 : r ^ l ≤ r ^ (n₀ + 1) := pow_le_pow_of_le_one hr0.le h_le_hyp_11036.le hn₀
  rw [h_step_hyp_17550, add_re, h_eq_hyp_1326, re_ofReal_mul]
  set X := r ^ n₀ * (exp (↑n₀ * ↑ω * I) * δ).re with hX
  set Y := (∑ n ∈ (Finset.range l).erase n₀, circleMap 0 r ω ^ n * (IsAbsExistsPred100 y n 0 i - IsAbsExistsPred100 y n 0 j)).re with hY
  have h_abs_hyp_116 : |X| = r ^ n₀ * κ := by rw [hX, abs_mul, abs_of_pos hpos]
  have h_abs_le_hyp_152 : |Y| ≤ r ^ (n₀ + 1) * C := (abs_re_le_norm _).trans h_prod_mem_hyp_4
  have h3 : |X| ≤ |X + Y| + |Y| := by simpa using abs_sub (X + Y) Y
  have hA : 2 * B * r ^ l ≤ 2 * B * r ^ (n₀ + 1) := mul_le_mul_of_nonneg_left h_sum_eq_hyp_28 (by positivity)
  have hk : 0 < κ - r * (C + 2 * B) := by nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 := mul_pos hpos hk
  rw [pow_succ] at h_abs_le_hyp_152 hA
  nlinarith

private lemma core_arithmetic_exists_of_cont_inj_lem (y : ℂ → Fin d → ℂ) (r ω B : ℝ) (L : ℕ) (hL : 0 < L) (hr0 : 0 < r) (hB0 : 0 ≤ B)
    (hr : ∀ s : ℂ, ‖s‖ = r → Function.Injective (y s) ∧
      (∀ n ∈ Finset.range (L + 2), ‖IsAbsExistsPred100 y n s‖ ≤ B) ∧ ContinuousAt y s)
    (he : ∀ l ∈ Finset.range (L + 2), ∀ i j, (∃ n < l, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j) →
      2 * B * r ^ l < |(coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j).re|)
    (hN : ∀ i j, i ≠ j → ∃ n < L + 1, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j) :
    ∃ (H : ℕ → Fin d → ℂ) (ρ : ℕ → Fin d → ℝ),
      0 < L ∧ H 1 = y 0 ∧ Function.Injective (H (L + 1)) ∧
      ∀ m : ℕ, ∃ Y : ℕ → ℝ → Fin d → ℂ, (∀ θ, Y 0 θ = y (circleMap 0 r (ω + m * θ))) ∧
        (∀ l θ, Y (l + 1) θ = H (l + 1) + exp (-(m * θ * I)) • (Y l θ - H (l + 1))) ∧
        (∀ l, Continuous (Y l)) ∧ (∀ l, Function.Periodic (Y l) (2 * Real.pi)) ∧
        ∀ l ≤ L, ∀ θ, Function.Injective (Y l θ) ∧ ∀ i, ‖Y l θ i - H (l + 1) i‖ ≤ ρ l i ∧
          ∀ j, H (l + 1) i ≠ H (l + 1) j → (H (l + 1) i).re + ρ l i < (H (l + 1) j).re - ρ l j ∨
            (H (l + 1) j).re + ρ l j < (H (l + 1) i).re - ρ l i := by
  have h_norm_hyp_178 : ‖circleMap 0 r ω‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
  have h_ne_zero_hyp_664 : circleMap 0 r ω ≠ 0 := fun h => by rw [h, norm_zero] at h_norm_hyp_178; exact (ne_of_lt hr0) h_norm_hyp_178
  have hdiff : ∀ l < L + 2, ∀ i j, coreArithmeticDef_16 y l (circleMap 0 r ω) i ≠ coreArithmeticDef_16 y l (circleMap 0 r ω) j →
      2 * B * r ^ l < |(coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j).re| := by
    intro l hl i j coeff_ne_zero_of_val_lem
    refine he l (Finset.mem_range.2 hl) i j ?_
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15900 y l _ i j h)
  refine ⟨fun l => coreArithmeticDef_16 y l (circleMap 0 r ω), fun l _ => B * r ^ (l + 1), hL, ?_, ?_,
    fun m => ⟨convexMeasureDef_32 y r ω m, fun θ => rfl, fun l θ => rfl, ?_, ?_, ?_⟩⟩
  · funext i
    simp [coreArithmeticDef_16, IsAbsExistsPred100]
  · intro i j hij
    simp only at hij
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨n, hn, hne'⟩ := hN i j coeff_ne_zero_of_val_lem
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
      show Continuous fun θ : ℝ => coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω) +
        exp (-(m * θ * I)) • (convexMeasureDef_32 y r ω m l θ - coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω))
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
      simp only [convexMeasureDef_32]
      rw [ih θ]
      congr 2
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-m, by push_cast; ring⟩
  · intro l hl θ
    have hns : ‖circleMap 0 r (ω + m * θ)‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
    obtain ⟨h_inj_hyp_86, finrank_le_lem_260, -⟩ := hr _ hns
    have h_step_hyp_46074 : ∀ (c : ℂ) (v : Fin d → ℂ) (i : Fin d), ‖(c • v) i‖ ≤ ‖c‖ * ‖v‖ := fun c v i => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, ‖convexMeasureDef_32 y r ω m l θ i - coreArithmeticDef_16 y (l + 1) (circleMap 0 r ω) i‖ ≤ B * r ^ (l + 1) := by
      intro i
      have h := congrFun (core_arithmetic_eq_lem_14666 y r ω m l θ) i
      rw [Pi.sub_apply] at h
      rw [h]
      refine (h_step_hyp_46074 _ _ i).trans ?_
      rw [norm_mul, norm_pow, h_norm_hyp_178, hns, ← pow_succ, mul_comm B]
      exact mul_le_mul_of_nonneg_left (finrank_le_lem_260 (l + 1) (Finset.mem_range.2 (by omega))) (by positivity)
    have hbd' : ∀ i, ‖convexMeasureDef_32 y r ω m l θ i - coreArithmeticDef_16 y l (circleMap 0 r ω) i‖ ≤ B * r ^ l := by
      intro i
      have h := congrFun (core_arithmetic_eq_lem_24666 y r ω m l θ) i
      rw [Pi.add_apply] at h
      rw [h, add_sub_cancel_left]
      refine (h_step_hyp_46074 _ _ i).trans ?_
      rw [norm_pow, h_norm_hyp_178, mul_comm B]
      exact mul_le_mul_of_nonneg_left (finrank_le_lem_260 l (Finset.mem_range.2 (by omega))) (by positivity)
    refine ⟨?_, fun i => ⟨supp_coeff_le_of_mvpoly_poly_lem_80 i, fun j coeff_ne_zero_of_val_lem => ?_⟩⟩
    · intro i j hij
      by_contra coeff_ne_zero_of_val_lem
      by_cases core_arithmetic_eq_lem_7230 : ∀ n < l, IsAbsExistsPred100 y n 0 i = IsAbsExistsPred100 y n 0 j
      · have artin_galois_eq_lem_3756 := abs_eq_lem_1116 y l (circleMap 0 r (ω + m * θ))
        have hH := core_arithmetic_eq_lem_15900 y l (circleMap 0 r (ω + m * θ)) i j core_arithmetic_eq_lem_7230
        have h_ne_zero_hyp_280 := core_arithmetic_eq_lem_15900 y l (circleMap 0 r ω) i j core_arithmetic_eq_lem_7230
        have h_abs_eq_hyp_10 : IsAbsExistsPred100 y l (circleMap 0 r (ω + m * θ)) i ≠ IsAbsExistsPred100 y l (circleMap 0 r (ω + m * θ)) j := by
          intro hw'
          apply coeff_ne_zero_of_val_lem (h_inj_hyp_86 _)
          rw [congrFun artin_galois_eq_lem_3756 i, congrFun artin_galois_eq_lem_3756 j]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH, hw']
        have hi := congrFun (core_arithmetic_eq_lem_24666 y r ω m l θ) i
        have hj := congrFun (core_arithmetic_eq_lem_24666 y r ω m l θ) j
        rw [hi, hj] at hij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_ne_zero_hyp_280, add_right_inj] at hij
        exact h_abs_eq_hyp_10 (mul_left_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_664) hij)
      · push Not at core_arithmetic_eq_lem_7230
        obtain ⟨n, hn, hne'⟩ := core_arithmetic_eq_lem_7230
        have h := he l (Finset.mem_range.2 (by omega)) i j ⟨n, hn, hne'⟩
        have hz : coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j =
            (convexMeasureDef_32 y r ω m l θ j - coreArithmeticDef_16 y l (circleMap 0 r ω) j) -
              (convexMeasureDef_32 y r ω m l θ i - coreArithmeticDef_16 y l (circleMap 0 r ω) i) := by rw [hij]; ring
        rw [hz] at h
        have h4 := (abs_re_le_norm _).trans (norm_sub_le
          (convexMeasureDef_32 y r ω m l θ j - coreArithmeticDef_16 y l (circleMap 0 r ω) j) (convexMeasureDef_32 y r ω m l θ i - coreArithmeticDef_16 y l (circleMap 0 r ω) i))
        have := hbd' i
        have := hbd' j
        linarith
    · have h := hdiff (l + 1) (by omega) i j coeff_ne_zero_of_val_lem
      rw [sub_re] at h
      rcases lt_abs.1 h with h | h
      · right; linarith
      · left; linarith

theorem tensor_liouville_exists_lem_56 {d : ℕ} (y : ℂ → Fin d → ℂ) (hy : AnalyticAt ℂ y 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s))
    (core_arithmetic_eq_of_has_deriv_lem_2 : ∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) :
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
  have hw : ∀ n, HasFPowerSeriesAt (IsAbsExistsPred100 y n) (FormalMultilinearSeries.fslope^[n] p) 0 :=
    fun n => hp.has_fpower_series_iterate_dslope_fslope n
  have hcoeff : ∀ n, IsAbsExistsPred100 y n 0 = p.coeff n := fun n => by
    rw [← (hw n).coeff_zero 1, ← FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  have hsep : ∀ i j, i ≠ j → ∃ n, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j := by
    intro i j hij
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h_step_hyp_47996 : ∀ᶠ z in 𝓝 (0 : ℂ), y z i = y z j := by
      filter_upwards [hp.eventually_hasSum] with z hz
      rw [zero_add] at hz
      have hzi := (Pi.hasSum.1 hz) i
      have h_step_hyp_364 := (Pi.hasSum.1 hz) j
      refine hzi.unique ?_
      convert h_step_hyp_364 using 1
      funext n
      simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Pi.smul_apply, ← hcoeff, core_arithmetic_eq_lem_7230 n]
    obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (hinj.and (nhdsWithin_le_nhds h_step_hyp_47996)).exists
    exact hij (matrix_linear_eq_lem_13028 hz2)
  choose! N hN using hsep
  set L : ℕ := 1 + ∑ i, ∑ j, N i j with hL
  have h_ne_zero_hyp_354 : ∀ i j, N i j < L + 1 := by
    intro i j
    have h1 : N i j ≤ ∑ j', N i j' :=
      Finset.single_le_sum (f := fun j' => N i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j', N i j' ≤ ∑ i', ∑ j', N i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j', N i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℂ), S = ((Finset.range (L + 2) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    (fun q : ℕ × Fin d × Fin d => (q.1, IsAbsExistsPred100 y q.1 0 q.2.1 - IsAbsExistsPred100 y q.1 0 q.2.2))).filter (fun q => q.2 ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ := core_arithmetic_ne_zero_lem_344 S (by
    intro q hq
    rw [hS, Finset.mem_filter, Finset.mem_image] at hq
    obtain ⟨⟨⟨n, i, j⟩, -, rfl⟩, coeff_ne_zero_of_val_lem⟩ := hq
    refine ⟨coeff_ne_zero_of_val_lem, fun h0 h_coeff_eq_hyp_16 => ?_⟩
    simp only at h0 h_coeff_eq_hyp_16 coeff_ne_zero_of_val_lem
    subst h0
    apply coeff_ne_zero_of_val_lem
    change (y 0 i - y 0 j).re = 0 at h_coeff_eq_hyp_16
    change y 0 i - y 0 j = 0
    rw [sub_re, sub_eq_zero] at h_coeff_eq_hyp_16
    rw [core_arithmetic_eq_of_has_deriv_lem_2 i j h_coeff_eq_hyp_16, sub_self])
  have h_mem_hyp_3954 : ∀ n < L + 2, ∀ i j, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j → (n, IsAbsExistsPred100 y n 0 i - IsAbsExistsPred100 y n 0 j) ∈ S := by
    intro n hn i j coeff_ne_zero_of_val_lem
    rw [hS, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(n, i, j), by simp [hn], rfl⟩, sub_ne_zero.2 coeff_ne_zero_of_val_lem⟩
  refine ⟨ω, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ n ∈ Finset.range (L + 2), (‖IsAbsExistsPred100 y n 0‖ + 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun n _ => by positivity
  have hbound : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ n ∈ Finset.range (L + 2), ‖IsAbsExistsPred100 y n s‖ ≤ B := by
    rw [Filter.eventually_all_finset]
    intro n hn
    filter_upwards [((hw n).continuousAt.norm).eventually (gt_mem_nhds (lt_add_one ‖IsAbsExistsPred100 y n 0‖))] with s
      (hs : ‖IsAbsExistsPred100 y n s‖ < ‖IsAbsExistsPred100 y n 0‖ + 1)
    rw [hB]
    exact hs.le.trans (Finset.single_le_sum (f := fun n => ‖IsAbsExistsPred100 y n 0‖ + 1) (fun _ _ => by positivity) hn)
  have hcont : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt y s := by
    filter_upwards [(hp.analyticAt).eventually_analyticAt] with s hs using hs.continuousAt
  have h_step_hyp_52550 := norm_eq_lem_62 (hinj.and (nhdsWithin_le_nhds (hbound.and hcont)))
  have hest : ∀ l ∈ Finset.range (L + 2), ∀ i j, (∃ n < l, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * B * r ^ l <
        |(coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j).re| := by
    intro l hl i j hex
    have hn₀ := Nat.find_spec hex
    refine abs_eventually_lem_60 y ω B hB0 l (Nat.find hex) i j hn₀.1 (fun n hn => ?_) ?_
    · have h := Nat.find_min hex hn
      push Not at h
      exact h (hn.trans hn₀.1)
    · exact hω (Nat.find hex, IsAbsExistsPred100 y (Nat.find hex) 0 i - IsAbsExistsPred100 y (Nat.find hex) 0 j)
        (h_mem_hyp_3954 _ (by have := Finset.mem_range.1 hl; omega) i j hn₀.2)
  have h_step_hyp_59948 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l ∈ Finset.range (L + 2), ∀ i j,
      (∃ n < l, IsAbsExistsPred100 y n 0 i ≠ IsAbsExistsPred100 y n 0 j) →
      2 * B * r ^ l < |(coreArithmeticDef_16 y l (circleMap 0 r ω) i - coreArithmeticDef_16 y l (circleMap 0 r ω) j).re| := by
    rw [Filter.eventually_all_finset]
    intro l hl
    simp only [Filter.eventually_all]
    intro i j h
    exact hest l hl i j h
  filter_upwards [h_step_hyp_52550, h_step_hyp_59948, self_mem_nhdsWithin] with r hr he hr0
  rw [Set.mem_Ioi] at hr0
  exact ⟨L, core_arithmetic_exists_of_cont_inj_lem y r ω B L (by omega) hr0 hB0 hr he fun i j hij => ⟨N i j, h_ne_zero_hyp_354 i j, hN i j hij⟩⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs3586
