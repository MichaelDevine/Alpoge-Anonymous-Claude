import Proofs.WittSubspace.Subspace2InfPlaceFinPart8
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem log_prop_of_sum_lem_4 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have diff_on_diff_exists_lem_8 : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have log_height_le_lem_26 : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [log_height_le_lem_26, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hn]

omit [NumberField K] in
private theorem lin_indep_eq_lem_86 (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => wittSubspaceDef_928 (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_le_hyp_10348, h_le_hyp_6126⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • wittSubspaceDef_928 (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_le_hyp_10348, zero_smul, zero_add]
    simpa only [h_le_hyp_6126] using hg
  have h_step_hyp_46074 : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, wittSubspaceDef_928, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_le_hyp_10348
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := h_step_hyp_46074 s
      rw [h_le_hyp_10348, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := h_step_hyp_46074 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_le_hyp_6126 i]
  exact hG _

omit [NumberField K] in
private theorem witt_subspace_eq_zero_of_sum_lem_2 {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    wittSubspaceDef_928 n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, wittSubspaceDef_928]
    linear_combination hx
  · simp [dotProduct, wittSubspaceDef_928, Fin.succ_ne_zero, Fin.succ_inj]

theorem witt_subspace_ne_zero_lem_250 : InfPlaceFinPlaceFinrankStruct2 := by
  classical
  intro K _ _ n hn x hsum h_eq_hyp_8556
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := h_eq_hyp_8556 {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have h_eq_hyp_2950 := witt_subspace_eq_zero_of_sum_lem_2 x hsum
  have h_eq_hyp_6924 : ∀ (w : InfinitePlace K) r,
      w (wittSubspaceDef_928 n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [h_eq_hyp_2950 r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h_step_hyp_38258 : ∀ (v : FinitePlace K) r,
      v (wittSubspaceDef_928 n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [h_eq_hyp_2950 r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h_eq_hyp_9532 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h_mem_hyp_2954 : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm w x := fun w => exists_eq_ciSup_of_finite
  have h_step_hyp_11646 : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm v x := fun v => exists_eq_ciSup_of_finite
  choose matrix_eq_lem_622 h_mem_hyp_2954 using h_mem_hyp_2954
  choose h_lt_hyp_1158 h_step_hyp_11646 using h_step_hyp_11646
  have h_step_hyp_63098 : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => by
    rw [← h_mem_hyp_2954 w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have h_step_hyp_32450 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => by
    rw [← h_step_hyp_11646 v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have convexMeasureDef_844 : ∀ w : InfinitePlace K, infiniteNorm w x ≤ n * infiniteNorm w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [h_eq_hyp_9532, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have cardDef_78 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 * finiteNorm v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [h_eq_hyp_9532, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have h_step_hyp_19000 : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v core_arithmetic_eq_lem_15176 => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, core_arithmetic_eq_lem_15176⟩))
  have h_step_hyp_56656 : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v core_arithmetic_eq_lem_15176 r
    by_contra h
    exact core_arithmetic_eq_lem_15176 (Finset.mem_coe.mp (h_step_hyp_19000 r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with h_step_hyp_50862
  have h_le_hyp_10786 : ∀ v, ¬ P v → ∀ r, finiteNorm v x = v (x r) := by
    intro v core_arithmetic_eq_lem_15176 r
    simp only [h_step_hyp_50862, not_exists, not_not] at core_arithmetic_eq_lem_15176
    unfold finiteNorm
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => core_arithmetic_eq_lem_15176 i r]
    exact ciSup_const
  have h_eq_hyp_6392 : ∀ v, P v → v ∈ U := by
    intro v core_arithmetic_eq_lem_15176
    by_contra h
    obtain ⟨i, j, hij⟩ := core_arithmetic_eq_lem_15176
    exact hij (by rw [h_step_hyp_56656 v h i, h_step_hyp_56656 v h j])
  set T := U.filter P with h_step_hyp_60652
  refine ⟨T, fun w => (matrix_eq_lem_622 w).succAbove, fun v => (h_lt_hyp_1158 v).succAbove,
    And.intro (fun w => lin_indep_eq_lem_86 n _)
      (fun v _ => lin_indep_eq_lem_86 n _), ?_, ?_⟩
  ·
    unfold finPlaceIdealNormIdealDef_4 IsFinPlaceIdealNormIdealExistsPred4
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), h_step_hyp_60652, Finset.sum_filter]
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    refine Finset.mem_coe.mpr (h_eq_hyp_6392 v ?_)
    by_contra h
    exact core_arithmetic_eq_lem_15176 (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have core_arithmetic_exists_lem_828 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have h_step_hyp_6248 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h_step_hyp_31510 : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v core_arithmetic_eq_lem_15176
      by_contra h
      apply Function.mem_mulSupport.mp core_arithmetic_eq_lem_15176
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (h_eq_hyp_6392 v hp))
      rw [h_le_hyp_10786 v hP 0, h_step_hyp_56656 v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have h_step_hyp_12328 : Real.log (relativeLogHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        ∑ v ∈ U, Real.log (finiteNorm v x) := by
      unfold relativeLogHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ h_step_hyp_31510]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (h_step_hyp_63098 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (h_step_hyp_32450 v).ne'),
        Real.log_prod fun w _ => (pow_pos (h_step_hyp_63098 w) _).ne', Real.log_prod fun v _ => (h_step_hyp_32450
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (h_step_hyp_19000 r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm v x) with he
    have h_log_sum_mem_hyp_4 : ∑ v ∈ U, Real.log (finiteNorm v x) = ∑ v ∈ T, Real.log (finiteNorm v x) + e := by
      rw [he, h_step_hyp_60652, Finset.sum_filter_add_sum_filter_not]
    have h_log_sum_mem_hyp_20 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← h_step_hyp_60652]
      congr 1
      exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h_le_hyp_10786 v (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
          w (wittSubspaceDef_928 n ((matrix_eq_lem_622 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [h_eq_hyp_6924]
      rw [← h_mem_hyp_2954 w]
      exact log_prop_of_sum_lem_4 (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (matrix_eq_lem_622 w) core_arithmetic_le_lem_1142 (by show w (x (matrix_eq_lem_622 w)) ≤ _; rw [h_mem_hyp_2954 w]; exact convexMeasureDef_844 w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (wittSubspaceDef_928 n ((h_lt_hyp_1158 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [h_step_hyp_38258]
      rw [← h_step_hyp_11646 v]
      have := log_prop_of_sum_lem_4 (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (h_lt_hyp_1158 v) one_pos (by show v (x (h_lt_hyp_1158 v)) ≤ _; rw [h_step_hyp_11646 v]; exact cardDef_78 v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have h_sum_hyp_230 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm w (fun j : Fin n => x j.succ) /
            w (wittSubspaceDef_928 n ((matrix_eq_lem_622 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← h_step_hyp_6248, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have h_step_hyp_46852 : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v (fun j : Fin n => x j.succ) /
          v (wittSubspaceDef_928 n ((h_lt_hyp_1158 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have h_sum_hyp_16 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, h_log_sum_mem_hyp_20 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold infPlaceFinPlaceDef affineHeight
    beta_reduce
    rw [← hd, le_div_iff₀ core_arithmetic_exists_lem_828]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeLogHeight x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeLogHeight x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, h_step_hyp_12328, h_log_sum_mem_hyp_4]
    linarith [h_sum_hyp_230, h_step_hyp_46852, h_sum_hyp_16]

end ExplicitBounds.WittSubspaceNs696
