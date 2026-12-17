import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_subset_lem_103 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.aux_decl_76 φ ⊆ U.aux_decl_76 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold aux_sym_2191.aux_sym_127
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private theorem aux_le_lem_185 (D : ℤ → ℝ) (h : ∀ i, 2 * D i ≤ D (i + 1) + D (i - 1)) (i : ℤ) :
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

private theorem tendsto_nhds_lem_49 (t : ℝ) : Tendsto (fun x : ℝ => (⌊x * t⌋ : ℝ) / x) atTop (𝓝 t) := by
  have aux_sym_8976 : Tendsto (fun x : ℝ => t - 1 / x) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id (α := ℝ))
    simpa using (tendsto_const_nhds (x := t)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' aux_sym_8976 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx, sub_mul, one_div, inv_mul_cancel₀ hx.ne']
    have := Int.sub_one_lt_floor (x * t)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_iff₀ hx]
    have := Int.floor_le (x * t)
    linarith

private theorem aux_lem_386 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) (hU : U.auxDef_10289) :
    0 < U.aux_sym_377 := by
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hcard := (l.aux_sym_8886 n X U hU.1).2.1 (U.p x) (hU.1.2.1 x hx)
  rw [← hcard]
  exact (Set.ncard_pos (hU.1.2.2.2 (U.p x))).2 ⟨x, hx, rfl⟩

private theorem aux_le_lem_9134 (l : AuxNs263) (aux_sym_8654 : auxDef_10079) {X : Type} [TopologicalSpace X] {n : ℕ}
    (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) : U.aux_sym_10069 U.α ≤ U.aux_sym_377 := by
  have aux_sym_3024 := l.aux_sym_11016 _ X U hU
  have h_step_13895 : U.AuxNs670 U.α := aux_sym_3024.2.2.2.2.2.2.1
  have h_step_1076 : U.AuxNs670 0 := aux_sym_3024.2.2.2.2.2.1
  have hα0 : ∀ x, 0 ≤ U.α x := fun x => Real.log_nonneg (by
    have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith)
  have hlim : Tendsto (fun m : ℕ => (((n + 1).factorial * dim (U.aux_decl_76 (0 + (m : ℝ) • U.α)) : ℕ) : ℝ) / m ^ (n + 1))
      atTop (𝓝 U.aux_sym_377) := by
    have := ((aux_sym_8654 n X U hU).2 0 h_step_1076).2.1
    simpa using this
  have key : ∀ ε : ℝ, 0 < ε → limsup (fun s : ℝ => ((n + 1).factorial * dim (U.aux_decl_76 (s • (U.α + ε • U.α))) : ℝ) /
      s ^ (n + 1)) atTop ≤ U.aux_sym_377 * (1 + ε) ^ (n + 1) := by
    intro ε hε
    have aux_sym_3785 : (0 : ℝ) < 1 + ε := by linarith
    let m : ℝ → ℕ := fun s => ⌈s * (1 + ε)⌉₊
    have hm : Tendsto m atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_mul_const aux_sym_3785)
    have h_step_28292 : Tendsto (fun s => (m s : ℝ) / s) atTop (𝓝 (1 + ε)) := by
      have h1 := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const aux_sym_3785)).mul_const (1 + ε)
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [Function.comp_apply, id, m]
      field_simp
    have hg : Tendsto (fun s : ℝ => ((((n + 1).factorial * dim (U.aux_decl_76 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        (m s : ℝ) ^ (n + 1)) * ((m s : ℝ) / s) ^ (n + 1)) atTop (𝓝 (U.aux_sym_377 * (1 + ε) ^ (n + 1))) :=
      (hlim.comp hm).mul (h_step_28292.pow _)
    have h_step_8699 : ∀ᶠ s : ℝ in atTop, 0 < s ∧ 0 < (m s : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with s hs
      refine ⟨hs, ?_⟩
      have : 0 < s * (1 + ε) := by positivity
      exact_mod_cast Nat.ceil_pos.2 this
    have hg' : Tendsto (fun s : ℝ => (((n + 1).factorial * dim (U.aux_decl_76 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) /
        s ^ (n + 1)) atTop (𝓝 (U.aux_sym_377 * (1 + ε) ^ (n + 1))) := by
      refine hg.congr' ?_
      filter_upwards [h_step_8699] with s hs
      obtain ⟨hs0, hm0⟩ := hs
      show _ = _
      rw [div_pow, div_mul_div_comm, mul_comm ((m s : ℝ) ^ (n + 1)), mul_div_mul_right _ _ (by positivity)]
    have hle : ∀ᶠ s : ℝ in atTop, ((n + 1).factorial * dim (U.aux_decl_76 (s • (U.α + ε • U.α))) : ℝ) / s ^ (n + 1) ≤
        (((n + 1).factorial * dim (U.aux_decl_76 (0 + (m s : ℝ) • U.α)) : ℕ) : ℝ) / s ^ (n + 1) := by
      filter_upwards [h_step_8699] with s hs
      have h_step_6903 : U.AuxNs627 (0 + (m s : ℝ) • U.α) :=
        Submodule.add_mem _ (Submodule.zero_mem _) (Submodule.smul_mem _ _ (Submodule.subset_span h_step_13895))
      have := ((l.fld_1041 _ X U hU).2 _ h_step_6903).1
      have hsub : U.aux_decl_76 (s • (U.α + ε • U.α)) ⊆ U.aux_decl_76 (0 + (m s : ℝ) • U.α) := aux_subset_lem_103 U fun x => by
        have hc : s * (1 + ε) ≤ (m s : ℝ) := Nat.le_ceil _
        have := hα0 x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
        nlinarith
      have hd : dim (U.aux_decl_76 (s • (U.α + ε • U.α))) ≤ dim (U.aux_decl_76 (0 + (m s : ℝ) • U.α)) :=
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
  unfold aux_sym_2191.aux_sym_10069
  by_cases hb : BddBelow (range fun ε : Ioi (0 : ℝ) => limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.aux_decl_76 (s • (U.α + (ε : ℝ) • U.α))) : ℝ) / s ^ (n + 1)) atTop)
  · have ht : Tendsto (fun ε : ℝ => (U.aux_sym_377 : ℝ) * (1 + ε) ^ (n + 1)) (𝓝[>] 0) (𝓝 (U.aux_sym_377 : ℝ)) := by
      have : Tendsto (fun ε : ℝ => (U.aux_sym_377 : ℝ) * (1 + ε) ^ (n + 1)) (𝓝 0) (𝓝 ((U.aux_sym_377 : ℝ) * (1 + 0) ^ (n + 1))) :=
        ((continuous_const.add continuous_id).pow _ |>.const_smul (U.aux_sym_377 : ℝ)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    exact (ciInf_le hb ⟨ε, hε⟩).trans (key ε hε)
  · rw [Real.iInf_of_not_bddBelow hb]
    positivity

private theorem aux_le_lem_2858 (l : AuxNs263) (aux_sym_4293 : AuxNs4497) (aux_sym_2842 : auxDef_10178) (aux_sym_7572 : frequentlyFilterDef) (aux_sym_8654 : auxDef_10079)
    {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X (n + 1)) (hU : U.auxDef_10289) (B : X → ℝ)
    (hB : U.AuxNs670 B) (t : ℝ) : U.aux_sym_377 + t * ((n + 1) * U.aux_sym_8850 B) ≤ U.aux_sym_10069 (U.α + t • B) := by
  classical
  have hS := hU.1
  have aux_sym_3024 := l.aux_sym_11016 _ X U hS
  have hα : U.AuxNs670 U.α := aux_sym_3024.2.2.2.2.2.2.1
  have h0 : U.AuxNs670 0 := aux_sym_3024.2.2.2.2.2.1
  have aux_sym_939 : ∀ a b : ℝ, U.AuxNs627 (a • U.α + b • B) := fun a b =>
    Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span hα))
      (Submodule.smul_mem _ b (Submodule.subset_span hB))
  obtain ⟨c, hc⟩ := aux_sym_2842 (n + 1) X U B hS (Submodule.subset_span hB)
  set D : ℕ → ℤ → ℝ := fun j i => (dim (U.aux_decl_76 ((j : ℝ) • U.α + (i : ℝ) • B)) : ℝ) with h_step_7547
  have hconv : ∀ j : ℕ, ∀ i : ℤ, D j 0 + i * (D j 1 - D j 0) ≤ D j i := by
    intro j
    apply aux_le_lem_185
    intro i
    have h := aux_sym_4293.aux_sym_4842 (n + 1) X U ((j : ℝ) • U.α + (i : ℝ) • B) B hU (aux_sym_939 _ _) hB
    have e1 : (j : ℝ) • U.α + (i : ℝ) • B + B = (j : ℝ) • U.α + ((i + 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    have e2 : (j : ℝ) • U.α + (i : ℝ) • B - B = (j : ℝ) • U.α + ((i - 1 : ℤ) : ℝ) • B := by
      ext x; simp; ring
    rw [e1, e2] at h
    simp only [h_step_7547]
    exact_mod_cast h
  have habs : ∀ j : ℕ, D j ⌊((j + c : ℕ) : ℝ) * t⌋ ≤
      dim (U.aux_decl_76 (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) := by
    intro j
    have hθ : -(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Int.lt_floor_add_one (((j + c : ℕ) : ℝ) * t)],
        by linarith [Int.floor_le (((j + c : ℕ) : ℝ) * t)]⟩
    have h := (hc ((j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B) (aux_sym_939 _ _) _ hθ).1
    have e1 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B +
        (-(((j + c : ℕ) : ℝ) * t - ⌊((j + c : ℕ) : ℝ) * t⌋)) • B =
        (j : ℝ) • U.α + ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) • B := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (j : ℝ) • U.α + (((j + c : ℕ) : ℝ) * t) • B + (c : ℝ) • U.α =
        ((j + c : ℕ) : ℝ) • (U.α + t • B) + 0 := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring
    rw [e1, e2] at h
    simp only [h_step_7547]
    exact_mod_cast h
  have h_step_10544 := ((aux_sym_8654 n X U hS).2 0 h0).2.1
  have h_step_48900 := ((aux_sym_8654 n X U hS).2 B hB).2.2
  have hD0 : ∀ j : ℕ, D j 0 = dim (U.aux_decl_76 (0 + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((0 : ℤ) : ℝ) • B = 0 + (j : ℝ) • U.α := by ext x; simp
    simp only [h_step_7547, e]
  have hD1 : ∀ j : ℕ, D j 1 = dim (U.aux_decl_76 (B + (j : ℝ) • U.α)) := by
    intro j
    have e : (j : ℝ) • U.α + ((1 : ℤ) : ℝ) • B = B + (j : ℝ) • U.α := by ext x; simp; ring
    simp only [h_step_7547, e]
  set G : ℕ → ℝ := fun j => ((n + 1).factorial : ℝ) *
    (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) / ((j + c : ℕ) : ℝ) ^ (n + 1) with h_step_15761
  have hr : Tendsto (fun j : ℕ => (j : ℝ) / ((j + c : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (c : ℝ)
  have hk : Tendsto (fun j : ℕ => ((j + c : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c)
  have hi := (tendsto_nhds_lem_49 t).comp hk
  have hlim := (h_step_10544.mul (hr.pow (n + 1))).add
    (((tendsto_const_nhds (x := ((n : ℝ) + 1))).mul hi).mul h_step_48900 |>.mul (hr.pow n))
  have hG : Tendsto G atTop (𝓝 (U.aux_sym_377 + t * ((n + 1) * U.aux_sym_8850 B))) := by
    have e : (U.aux_sym_377 : ℝ) * 1 ^ (n + 1) + (n + 1) * t * U.aux_sym_8850 B * 1 ^ n = U.aux_sym_377 + t * ((n + 1) * U.aux_sym_8850 B) := by
      ring
    rw [← e]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjc : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply, h_step_15761, hD0, hD1, zero_add]
    generalize (dim (U.aux_decl_76 ((j : ℝ) • U.α)) : ℝ) = d0
    generalize (dim (U.aux_decl_76 (B + (j : ℝ) • U.α)) : ℝ) = d1
    generalize ((⌊((j + c : ℕ) : ℝ) * t⌋ : ℤ) : ℝ) = i
    generalize hk' : ((j + c : ℕ) : ℝ) = k at hjc ⊢
    have aux_sym_6142 : k ≠ 0 := hjc.ne'
    have hj0 : (j : ℝ) ≠ 0 := hj'.ne'
    rw [Nat.factorial_succ]
    push_cast
    simp only [div_pow]
    field_simp
    ring
  apply le_of_forall_sub_le
  intro η hη
  refine (aux_sym_7572 n X U (U.α + t • B) _ hS (by simpa using aux_sym_939 1 t)).1 0 (Submodule.zero_mem _) ?_
  rw [frequently_atTop]
  intro a
  obtain ⟨J, aux_sym_5952⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds (sub_lt_self _ hη)))
  refine ⟨((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ), ?_, ?_⟩
  · have := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) + 1 ≤ ((max J (⌈a⌉₊ + 1) + c : ℕ) : ℝ) := by
      exact_mod_cast (le_max_right J (⌈a⌉₊ + 1)).trans (Nat.le_add_right _ c)
    linarith
  · set j := max J (⌈a⌉₊ + 1)
    have hs : (0 : ℝ) < ((j + c : ℕ) : ℝ) := by
      have : 1 ≤ j := (Nat.le_add_left 1 _).trans (le_max_right _ _)
      exact_mod_cast (show 0 < j + c by omega)
    have h_step_26091 := aux_sym_5952 j (le_max_left _ _)
    have hmul : G j * ((j + c : ℕ) : ℝ) ^ (n + 1) =
        ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := by
      simp only [h_step_15761]
      field_simp
    have hf : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
    calc (U.aux_sym_377 + t * ((n + 1) * U.aux_sym_8850 B) - η) * ((j + c : ℕ) : ℝ) ^ (n + 1)
        ≤ G j * ((j + c : ℕ) : ℝ) ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_right h_step_26091.le; positivity
      _ = ((n + 1).factorial : ℝ) * (D j 0 + ⌊((j + c : ℕ) : ℝ) * t⌋ * (D j 1 - D j 0)) := hmul
      _ ≤ ((n + 1).factorial : ℝ) * D j ⌊((j + c : ℕ) : ℝ) * t⌋ :=
          mul_le_mul_of_nonneg_left (hconv j _) hf
      _ ≤ ((n + 1).factorial : ℝ) * dim (U.aux_decl_76 (((j + c : ℕ) : ℝ) • (U.α + t • B) + 0)) :=
          mul_le_mul_of_nonneg_left (habs j) hf

theorem aux_lem_8161 : auxDef_7362 := by
  intro l aux_sym_4293 aux_sym_2842 aux_sym_7572 aux_sym_8654 n X _ U hU
  refine ⟨aux_lem_386 l U hU, le_antisymm (aux_le_lem_9134 l aux_sym_8654 U hU.1) ?_,
    fun B hB t => aux_le_lem_2858 l aux_sym_4293 aux_sym_2842 aux_sym_7572 aux_sym_8654 U hU B hB t⟩
  have h0 : U.AuxNs670 0 := (l.aux_sym_11016 _ X U hU.1).2.2.2.2.2.1
  simpa using aux_le_lem_2858 l aux_sym_4293 aux_sym_2842 aux_sym_7572 aux_sym_8654 U hU 0 h0 0

end aux_sym_5167.aux_sym_7962.aux_sym_116
