import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

private theorem matrix_linear_subset_lem_38 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.matrix_linear_eventually_lem_2 φ ⊆ U.matrix_linear_eventually_lem_2 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold MatrixLinearNs626.mass_2
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private theorem matrix_linear_le_lem_58 (D : ℤ → ℝ) (h : ∀ i, 2 * D i ≤ D (i + 1) + D (i - 1)) (i : ℤ) :
    D 0 + i * (D 1 - D 0) ≤ D i := by
  have hΔ : Monotone fun j : ℤ => D (j + 1) - D j := by
    refine monotone_int_of_le_succ fun j => ?_
    have := h (j + 1)
    rw [add_sub_cancel_right] at this
    linarith
  have hpos : ∀ m : ℕ, D 0 + m * (D 1 - D 0) ≤ D m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have := hΔ (show (0 : ℤ) ≤ k by positivity)
      simp only [zero_add] at this
      push_cast
      linarith
  have hneg : ∀ m : ℕ, D 0 - m * (D 1 - D 0) ≤ D (-m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have := hΔ (show -((k : ℤ) + 1) ≤ 0 by omega)
      have e : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      simp only [e, zero_add] at this
      push_cast
      linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact hpos m
  · push_cast
    linarith [hneg m]

private theorem tendsto_eq_lem_86 (t : ℝ) : Tendsto (fun x : ℝ => (⌊x * t⌋ : ℝ) / x) atTop (𝓝 t) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Tendsto (fun x : ℝ => t - 1 / x) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id (α := ℝ))
    simpa using (tendsto_const_nhds (x := t)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' polynomial_rings_le_of_mvpoly_poly_lem_152 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx, sub_mul, one_div, inv_mul_cancel₀ hx.ne']
    have := Int.sub_one_lt_floor (x * t)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_iff₀ hx]
    have := Int.floor_le (x * t)
    linarith

private theorem matrix_linear_lt_lem_2 (l : CoreArithmeticNs134) {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) (hU : U.IsMatrixLinearEqPred1430) :
    0 < U.deg_ne_lem := by
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hcard := (l.deriv_sum_eq_of_analytic_lem n X U hU.1).2.1 (U.p x) (hU.1.2.1 x hx)
  rw [← hcard]
  exact (Set.ncard_pos (hU.1.2.2.2 (U.p x))).2 ⟨x, hx, rfl⟩

private theorem matrix_linear_le_lem_2128 (l : CoreArithmeticNs134) (val_fld_5310 : FinrankSubmoduleStruct22) {X : Type} [TopologicalSpace X] {n : ℕ}
    (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) : U.convex_measure_eq_lem_7024 U.α ≤ U.deg_ne_lem := by
  have absDef_164 := l.matrix_linear_prop_of_norm_lem_16 _ X U hU
  have h_step_hyp_15734 : U.MatrixLinearNs220 U.α := absDef_164.2.2.2.2.2.2.1
  have h_step_hyp_1264 : U.MatrixLinearNs220 0 := absDef_164.2.2.2.2.2.1
  have hα0 : ∀ x, 0 ≤ U.α x := fun x => Real.log_nonneg (by
    have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith)
  have hlim : Tendsto (fun m : ℕ => (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (0 + (m : ℝ) • U.α)) : ℕ) : ℝ) / m ^ (n + 1))
      atTop (𝓝 U.deg_ne_lem) := by
    have := ((val_fld_5310 n X U hU).2 0 h_step_hyp_1264).2.1
    simpa using this
  have key : ∀ ε : ℝ, 0 < ε → limsup (fun s : ℝ => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (U.α + ε • U.α))) : ℝ) /
      s ^ (n + 1)) atTop ≤ U.deg_ne_lem * (1 + ε) ^ (n + 1) := by
    intro ε hε
    have prop_fld_734 : (0 : ℝ) < 1 + ε := by linarith
    let m : ℝ → ℕ := fun s => ⌈s * (1 + ε)⌉₊
    have hm : Tendsto m atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_mul_const prop_fld_734)
    have h_eq_hyp_4880 : Tendsto (fun s => (m s : ℝ) / s) atTop (𝓝 (1 + ε)) := by
      have h1 := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const prop_fld_734)).mul_const (1 + ε)
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [Function.comp_apply, id, m]
      field_simp
    have hg : Tendsto (fun s : ℝ => ((((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        (m s : ℝ) ^ (n + 1)) * ((m s : ℝ) / s) ^ (n + 1)) atTop (𝓝 (U.deg_ne_lem * (1 + ε) ^ (n + 1))) :=
      (hlim.comp hm).mul (h_eq_hyp_4880.pow _)
    have h_lt_hyp_344 : ∀ᶠ s : ℝ in atTop, 0 < s ∧ 0 < (m s : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with s hs
      refine ⟨hs, ?_⟩
      have : 0 < s * (1 + ε) := by positivity
      exact_mod_cast Nat.ceil_pos.2 this
    have hg' : Tendsto (fun s : ℝ => (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        s ^ (n + 1)) atTop (𝓝 (U.deg_ne_lem * (1 + ε) ^ (n + 1))) := by
      refine hg.congr' ?_
      filter_upwards [h_lt_hyp_344] with s hs
      obtain ⟨hs0, hm0⟩ := hs
      show _ = _
      rw [div_pow, div_mul_div_comm, mul_comm ((m s : ℝ) ^ (n + 1)), mul_div_mul_right _ _ (by positivity)]
    have hle : ∀ᶠ s : ℝ in atTop, ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (U.α + ε • U.α))) : ℝ) / s ^ (n + 1) ≤
        (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) / s ^ (n + 1) := by
      filter_upwards [h_lt_hyp_344] with s hs
      have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (0 + (m s : ℝ) • U.α) :=
        Submodule.add_mem _ (Submodule.zero_mem _) (Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_15734))
      have := ((l.val_fld_2340 _ X U hU).2 _ h_eq_hyp_1204).1
      have hsub : U.matrix_linear_eventually_lem_2 (s • (U.α + ε • U.α)) ⊆ U.matrix_linear_eventually_lem_2 (0 + (m s : ℝ) • U.α) := matrix_linear_subset_lem_38 U fun x => by
        have hc : s * (1 + ε) ≤ (m s : ℝ) := Nat.le_ceil _
        have := hα0 x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
        nlinarith
      have hd : dim (U.matrix_linear_eventually_lem_2 (s • (U.α + ε • U.α))) ≤ dim (U.matrix_linear_eventually_lem_2 (0 + (m s : ℝ) • U.α)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
      obtain ⟨hs0, -⟩ := hs
      rw [Nat.cast_mul]
      gcongr
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_) ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      positivity
    · filter_upwards [hle, hg'.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with s h1 h2
      exact h1.trans h2.le
  unfold MatrixLinearNs626.convex_measure_eq_lem_7024
  by_cases hb : BddBelow (range fun ε : Ioi (0 : ℝ) => limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (U.α + (ε : ℝ) • U.α))) : ℝ) / s ^ (n + 1)) atTop)
  · have ht : Tendsto (fun ε : ℝ => (U.deg_ne_lem : ℝ) * (1 + ε) ^ (n + 1)) (𝓝[>] 0) (𝓝 (U.deg_ne_lem : ℝ)) := by
      have : Tendsto (fun ε : ℝ => (U.deg_ne_lem : ℝ) * (1 + ε) ^ (n + 1)) (𝓝 0) (𝓝 ((U.deg_ne_lem : ℝ) * (1 + 0) ^ (n + 1))) :=
        ((continuous_const.add continuous_id).pow _ |>.const_smul (U.deg_ne_lem : ℝ)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    exact (ciInf_le hb ⟨ε, hε⟩).trans (key ε hε)
  · rw [Real.iInf_of_not_bddBelow hb]
    positivity

private theorem matrix_linear_le_lem_670 (l : CoreArithmeticNs134) (card_le_of_mvpoly_poly_lem_20 : CoreArithmeticNs2632) (witt_subspace_le_lem_306 : IsMatrixLinearExistsPred442) (val_fld_4584 : IsMatrixLinearFrequentlyPred4) (val_fld_5310 : FinrankSubmoduleStruct22)
    {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMatrixLinearEqPred1430) (B : X → ℝ)
    (hB : U.MatrixLinearNs220 B) (t : ℝ) : U.deg_ne_lem + t * ((n + 1) * U.IsAbsEventuallyPred14 B) ≤ U.convex_measure_eq_lem_7024 (U.α + t • B) := by
  classical
  have hS := hU.1
  have absDef_164 := l.matrix_linear_prop_of_norm_lem_16 _ X U hS
  have hα : U.MatrixLinearNs220 U.α := absDef_164.2.2.2.2.2.2.1
  have h0 : U.MatrixLinearNs220 0 := absDef_164.2.2.2.2.2.1
  have core_arithmetic_prop_of_prime_lem_8 : ∀ a b : ℝ, U.ConvexMeasureAlgebraNs (a • U.α + b • B) := fun a b =>
    Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span hα))
      (Submodule.smul_mem _ b (Submodule.subset_span hB))
  obtain ⟨c, hc⟩ := witt_subspace_le_lem_306 (n + 1) X U B hS (Submodule.subset_span hB)
  set D : ℕ → ℤ → ℝ := fun j i => (dim (U.matrix_linear_eventually_lem_2 ((j : ℝ) • U.α + (i : ℝ) • B)) : ℝ) with h_step_hyp_8568
  have hconv : ∀ j : ℕ, ∀ i : ℤ, D j 0 + i * (D j 1 - D j 0) ≤ D j i := by
    intro j
    apply matrix_linear_le_lem_58
    intro i
    have h := card_le_of_mvpoly_poly_lem_20.val_fld_2894 (n + 1) X U ((j : ℝ) • U.α + (i : ℝ) • B) B hU (core_arithmetic_prop_of_prime_lem_8 _ _) hB
    have e1 : (j : ℝ) • U.α + (i : ℝ) • B + B = (j : ℝ) • U.α + ((i + 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    have e2 : (j : ℝ) • U.α + (i : ℝ) • B - B = (j : ℝ) • U.α + ((i - 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    rw [e1, e2] at h
    simp only [h_step_hyp_8568]
    exact_mod_cast h
  have habs : ∀ j : ℕ, D j ⌊((j + c : ℕ) : ℝ) * t⌋ ≤
      dim (U.matrix_linear_eventually_lem_2 (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) := by
    intro j
    have hθ : -(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Int.lt_floor_add_one (((j + c : ℕ) : ℝ) * t)],
        by linarith [Int.floor_le (((j + c : ℕ) : ℝ) * t)]⟩
    have h := (hc ((j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B) (core_arithmetic_prop_of_prime_lem_8 _ _) _ hθ).1
    have e1 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B +
        (-(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋)) • B =
        (j : ℝ) • U.α + ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) • B := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B + (c : ℝ) • U.α =
        ((j + c : ℕ) : ℝ) • (U.α + t • B) + 0 := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring
    rw [e1, e2] at h
    simp only [h_step_hyp_8568]
    exact_mod_cast h
  have h_eq_hyp_1838 := ((val_fld_5310 n X U hS).2 0 h0).2.1
  have h_eq_hyp_8548 := ((val_fld_5310 n X U hS).2 B hB).2.2
  have hD0 : ∀ j : ℕ, D j 0 = dim (U.matrix_linear_eventually_lem_2 (0 + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((0 : ℤ) : ℝ) • B = 0 + (j : ℝ) • U.α := by ext x; simp
    simp only [h_step_hyp_8568, e]
  have hD1 : ∀ j : ℕ, D j 1 = dim (U.matrix_linear_eventually_lem_2 (B + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((1 : ℤ) : ℝ) • B = B + (j : ℝ) • U.α := by ext x; simp; ring
    simp only [h_step_hyp_8568, e]
  set G : ℕ → ℝ := fun j => ((n + 1).factorial : ℝ) *
    (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) / ((j + c : ℕ) : ℝ) ^ (n + 1) with h_step_hyp_17858
  have hr : Tendsto (fun j : ℕ => (j : ℝ) / ((j + c : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (c : ℝ)
  have hk : Tendsto (fun j : ℕ => ((j + c : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c)
  have hi := (tendsto_eq_lem_86 t).comp hk
  have hlim := (h_eq_hyp_1838.mul (hr.pow (n + 1))).add
    (((tendsto_const_nhds (x := ((n : ℝ) + 1))).mul hi).mul h_eq_hyp_8548 |>.mul (hr.pow n))
  have hG : Tendsto G atTop (𝓝 (U.deg_ne_lem + t * ((n + 1) * U.IsAbsEventuallyPred14 B))) := by
    have e : (U.deg_ne_lem : ℝ) * 1 ^ (n + 1) + (n + 1) * t * U.IsAbsEventuallyPred14 B * 1 ^ n = U.deg_ne_lem + t * ((n + 1) * U.IsAbsEventuallyPred14 B) := by
      ring
    rw [← e]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjc : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply, h_step_hyp_17858, hD0, hD1, zero_add]
    generalize (dim (U.matrix_linear_eventually_lem_2 ((j : ℝ) • U.α)) : ℝ) = d0
    generalize (dim (U.matrix_linear_eventually_lem_2 (B + (j : ℝ) • U.α)) : ℝ) = d1
    generalize ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) = i
    generalize hk' : ((j + c : ℕ) : ℝ) = k at hjc ⊢
    have core_arithmetic_exists_lem_758 : k ≠ 0 := hjc.ne'
    have hj0 : (j : ℝ) ≠ 0 := hj'.ne'
    rw [Nat.factorial_succ]
    push_cast
    simp only [div_pow]
    field_simp
    ring
  apply le_of_forall_sub_le
  intro η hη
  refine (val_fld_4584 n X U (U.α + t • B) _ hS (by simpa using core_arithmetic_prop_of_prime_lem_8 1 t)).1 0 (Submodule.zero_mem _) ?_
  rw [frequently_atTop]
  intro a
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds (sub_lt_self _ hη)))
  refine ⟨((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ), ?_, ?_⟩
  · have := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) + 1 ≤ ((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right J (⌈a⌉₊ + 1)).trans (Nat.le_add_right _ c)
    linarith
  · set j := max J (⌈a⌉₊ + 1)
    have hs : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by
      have : 1 ≤ j := (Nat.le_add_left 1 _).trans (le_max_right _ _)
      exact_mod_cast (show 0 < j + c by omega)
    have h_sum_le_hyp_66 := matrix_eq_zero_lem_168 j (le_max_left _ _)
    have hmul : G j * ((j + c : ℕ) : ℝ) ^ (n + 1) =
        ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := by
      simp only [h_step_hyp_17858]
      field_simp
    have hf : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
    calc (U.deg_ne_lem + t * ((n + 1) * U.IsAbsEventuallyPred14 B) - η) * ((j + c : ℕ) : ℝ) ^ (n + 1)
        ≤ G j * ((j + c : ℕ) : ℝ) ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right h_sum_le_hyp_66.le; positivity
      _ = ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := hmul
      _ ≤ ((n + 1).factorial : ℝ) * D j ⌊((j + c : ℕ) : ℝ) * t⌋ :=
          mul_le_mul_of_nonneg_left (hconv j _) hf
      _ ≤ ((n + 1).factorial : ℝ) * dim (U.matrix_linear_eventually_lem_2 (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) :=
          mul_le_mul_of_nonneg_left (habs j) hf

theorem matrix_linear_eq_lem_3446 : IsMatrixLinearEqPred1016 := by
  intro l card_le_of_mvpoly_poly_lem_20 witt_subspace_le_lem_306 val_fld_4584 val_fld_5310 n X _ U hU
  refine ⟨matrix_linear_lt_lem_2 l U hU, le_antisymm (matrix_linear_le_lem_2128 l val_fld_5310 U hU.1) ?_,
    fun B hB t => matrix_linear_le_lem_670 l card_le_of_mvpoly_poly_lem_20 witt_subspace_le_lem_306 val_fld_4584 val_fld_5310 U hU B hB t⟩
  have h0 : U.MatrixLinearNs220 0 := (l.matrix_linear_prop_of_norm_lem_16 _ X U hU.1).2.2.2.2.2.1
  simpa using matrix_linear_le_lem_670 l card_le_of_mvpoly_poly_lem_20 witt_subspace_le_lem_306 val_fld_4584 val_fld_5310 U hU 0 h0 0

end Arithmetic2.MilnorWood.CoreArithmeticNs56
