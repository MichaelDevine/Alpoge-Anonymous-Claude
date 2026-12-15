import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2 matrixNormSumDef)

private lemma compact_prop_of_cont_lem {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] {f : E → B} {s : Set B}
    (hf : IsCoveringMapOn f s) (hc : Continuous f) (hfin : ∀ x ∈ s, (f ⁻¹' {x}).Finite) {D : Set B}
    (hD : IsCompact D) (hDs : D ⊆ s) : IsCompact (f ⁻¹' D) := by
  have key : ∀ x ∈ D, ∃ N ∈ 𝓝 x, IsCompact (f ⁻¹' N) := by
    intro x hx
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x (hDs hx)
    obtain ⟨N, hN, h_step_hyp_43338, h_le_hyp_4490⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨N, hN, ?_⟩
    have : Finite (f ⁻¹' {x}) := (hfin x (hDs hx)).to_subtype
    have h_coeff_hyp_74 : IsCompact (Subtype.val ⁻¹' N : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 h_step_hyp_43338]
      exact h_le_hyp_4490
    have hcomp : IsCompact (Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' N : Set U) ×ˢ univ))) :=
      ((h_coeff_hyp_74.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert hcomp using 1
    ext e
    constructor
    · intro he
      have heU : e ∈ f ⁻¹' U := h_step_hyp_43338 he
      refine ⟨⟨e, heU⟩, ⟨H ⟨e, heU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show ((H ⟨e, heU⟩).1 : B) ∈ N
      rw [hH]
      exact he
    · rintro ⟨e', ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      have h := hH (H.symm q)
      rw [H.apply_symm_apply] at h
      show f (H.symm q : E) ∈ N
      rw [← h]
      exact hq
  choose! N hN h_le_hyp_4490 using key
  obtain ⟨t, h_le_hyp_3840, hcover⟩ := hD.elim_nhds_subcover N hN
  have hc' : IsCompact (⋃ x ∈ t, f ⁻¹' N x) := t.isCompact_biUnion fun x hx => h_le_hyp_4490 x (h_le_hyp_3840 x hx)
  refine hc'.of_isClosed_subset (hD.isClosed.preimage hc) ?_
  intro e he
  simpa using hcover he

private lemma matrix_linear_exists_of_cont_abs_lem {Y : Type} [TopologicalSpace Y] {C : MatrixLinearNs626 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hC : C.IsMvpolyPolyAbsNeZeroPred2)
    (hp : ContinuousOn C.p C.Ω) (h_mem_hyp_1056 : C.IsConvexMeasurePropPred2 β e σ r) {φ : Y → ℝ} (hφ : ContinuousOn φ C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ i s)| ≤ c) : ∃ M, ∀ y ∈ C.Ω, φ y ≤ M := by
  unfold MatrixLinearNs626.IsConvexMeasurePropPred2 at h_mem_hyp_1056
  obtain ⟨hr, hroots, hσ, hcov⟩ := h_mem_hyp_1056
  have hδ : ∀ i, ∃ δ > (0 : ℝ), ∃ c, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → |φ (σ i s)| ≤ c := by
    intro i
    obtain ⟨c, hc⟩ := hb i
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hc
    exact ⟨δ, hδ, c, fun s hs hsδ => h ⟨mem_ball_zero_iff.2 hsδ, hs⟩⟩
  choose δ h_lt_hyp_178 c hc using hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => h.2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < δ i ^ e i :=
    Filter.eventually_all.2 fun i =>
      eventually_of_mem (Ioo_mem_nhdsGT (pow_pos (h_lt_hyp_178 i) _)) fun _ h => h.2
  obtain ⟨ρ, h_lt_hyp_894, hρr, h_le_hyp_186⟩ := ((eventually_mem_nhdsWithin).and (h1.and h2)).exists
  have h_lt_hyp_894 : (0 : ℝ) < ρ := h_lt_hyp_894
  set D : Set (Space2 1) :=
    {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖} with hD
  have h_step_hyp_3686 : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({ξ : Space2 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
        {ξ | ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖})
      refine (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp ((continuous_apply 0).sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Space2 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 h_lt_hyp_894.le)).2 fun j => ?_
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hDs : D ⊆ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} := by
    intro ξ hξ h0
    have h_step_hyp_30254 : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have := hξ.2 (ξ 0) (by rwa [← h_step_hyp_30254])
    simp only [sub_self, norm_zero] at this
    linarith
  have hfin : ∀ ξ ∈ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0}, (C.Ω.domRestrict C.p ⁻¹' {ξ}).Finite :=
    fun ξ _ => (Set.Finite.preimage Subtype.val_injective.injOn (hC.2.2.2 ξ)).subset
      fun y hy => ⟨y.2, hy⟩
  have hKc := (compact_prop_of_cont_lem hC.2.2.1
    (continuousOn_iff_continuous_domRestrict.1 hp) hfin h_step_hyp_3686 hDs).image continuous_subtype_val
  have h_subset_hyp_24 : Subtype.val '' (C.Ω.domRestrict C.p ⁻¹' D) ⊆ C.Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨M₀, h_step_hyp_8892⟩ := hKc.bddAbove_image (hφ.mono h_subset_hyp_24)
  refine ⟨|M₀| + ∑ i, |c i|, fun y hy => ?_⟩
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases h_mem_hyp_2138 : C.p y ∈ D
  · have := h_step_hyp_8892 ⟨y, ⟨⟨y, hy⟩, h_mem_hyp_2138, rfl⟩, rfl⟩
    linarith [le_abs_self M₀]
  have h_norm_lt_hyp_46 : ρ⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < ρ := by
    by_contra hcon
    push Not at hcon
    exact h_mem_hyp_2138 ⟨hcon.1, fun b hb => hcon.2 b hb⟩
  have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ h_lt_hyp_894 hρr.le
  have hr' : r⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < r := by
    rcases h_norm_lt_hyp_46 with h | ⟨b, hb, h⟩
    · exact Or.inl (hinv.trans_lt h)
    · exact Or.inr ⟨b, hb, h.trans hρr⟩
  obtain ⟨⟨i, s⟩, ⟨hs, h_ne_zero_hyp_1246⟩, -⟩ := hcov y hy hr'
  obtain ⟨-, h_exists_hyp_174, -, h_step_hyp_35202⟩ := hσ i
  have hpy : C.p y 0 = convexMeasureDef_864 (β i) (e i) s := h_ne_zero_hyp_1246 ▸ (h_step_hyp_35202 s hs).2
  have ht : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have h_step_hyp_47216 : ‖s‖ ^ e i < ρ := by
    cases hβ : β i with
    | none =>
      have hn : ‖C.p y 0‖ = (‖s‖ ^ e i)⁻¹ := by
        rw [hpy, hβ]
        simp [convexMeasureDef_864, norm_inv, norm_pow]
      rcases h_norm_lt_hyp_46 with h | ⟨b, hb, h⟩
      · rw [hn] at h
        exact (inv_lt_inv₀ h_lt_hyp_894 ht).1 h
      · exfalso
        have h1 := (hroots b hb).1
        have h2 := norm_sub_norm_le (C.p y 0) b
        have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := inv_strictAnti₀ ht hs.2
        rw [hn] at h2
        linarith
    | some b' =>
      have hb' := h_exists_hyp_174 b' hβ
      have hn : ‖C.p y 0 - b'‖ = ‖s‖ ^ e i := by
        rw [hpy, hβ]
        simp [convexMeasureDef_864, norm_pow]
      rcases h_norm_lt_hyp_46 with h | ⟨b, hb, h⟩
      · exfalso
        have h1 := (hroots b' hb').1
        have h2 := norm_sub_norm_le (C.p y 0) b'
        rw [hn] at h2
        linarith [hs.2]
      · by_cases h_ne_zero_hyp_1932 : b = b'
        · rw [h_ne_zero_hyp_1932, hn] at h
          exact h
        · exfalso
          have h1 := (hroots b' hb').2 b hb h_ne_zero_hyp_1932
          have h2 : ‖b - b'‖ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := by
            calc ‖b - b'‖ = ‖(C.p y 0 - b') - (C.p y 0 - b)‖ := by congr 1; ring
              _ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := norm_sub_le _ _
          rw [hn] at h2
          linarith [hs.2]
  have hsδ : ‖s‖ < δ i := by
    by_contra IsSumExistsPred28
    push Not at IsSumExistsPred28
    have := pow_le_pow_left₀ (h_lt_hyp_178 i).le IsSumExistsPred28 (e i)
    linarith [h_le_hyp_186 i]
  have h_surj_hyp_32 := hc i s hs.1 hsδ
  rw [h_ne_zero_hyp_1246] at h_surj_hyp_32
  have := (abs_le.1 h_surj_hyp_32).2
  linarith [Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i),
    le_abs_self (c i), abs_nonneg M₀]

private lemma cont_prop_lem_56 (h_exists_hyp_148 : IsMvpolyPolyDerivNeZeroPred) {n : ℕ} {X : Type} [TopologicalSpace X]
    {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) : ContinuousOn φ U.Ω := by
  have hcont := (h_exists_hyp_148 n X U hU).2.2.2.2.2.1
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hpos⟩ := hB
    have hsq : ContinuousOn (fun x => ∑ i, ‖W i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hcont _ (hW i).1).norm).pow 2
    exact (hsq.log fun x hx => (hpos x hx).1.ne').congr fun x hx => (hpos x hx).2
  | zero => exact continuousOn_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

private lemma core_arithmetic_prop_lem_1286 {Y : Type} [TopologicalSpace Y] {C : MatrixLinearNs626 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (h_mem_hyp_1056 : C.IsConvexMeasurePropPred2 β e σ r)
    (i : Fin k) : C.IsMvpolyPolyCoeffEqZeroPred2 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := h_mem_hyp_1056
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hlt : IsOpen {s : ℂ | ‖s‖ ^ e i < r} := isOpen_lt (continuous_norm.pow _) continuous_const
  have hopen : IsOpen (IsNormAbsNeZeroPred2 (e i) r) := isOpen_ne.inter hlt
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 (e i) r := by
    have h0 : {s : ℂ | ‖s‖ ^ e i < r} ∈ 𝓝 (0 : ℂ) :=
      hlt.mem_nhds (by simp [zero_pow he.ne', hr])
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  have heq : (fun s => convexMeasureDef_864 (β i) (e i) s) =ᶠ[𝓝[≠] 0] fun s => C.p (σ i s) 0 :=
    matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s hs => (hmem s hs).2.symm
  refine MeromorphicAt.congr ?_ heq
  have deriv_coeff_nat_deg_le_lem_6 : AnalyticAt ℂ (fun s : ℂ => s ^ e i) 0 := by fun_prop
  cases β i with
  | none => exact deriv_coeff_nat_deg_le_lem_6.meromorphicAt.inv
  | some b => exact (analyticAt_const.add deriv_coeff_nat_deg_le_lem_6).meromorphicAt

theorem matrix_linear_eq_lem_5688 : IsCoreArithmeticEqPred486 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028 n X _ U A θ hU hθ diff_det_eq_of_matrix_lem_6 h_step_hyp_19934 Y _ C ι hC h_step_hyp_53436 hmaps absDef_164
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering
  have h_cont_hyp_76 : ContinuousOn (A.π ∘ ι) C.Ω := hcov.continuous.comp_continuousOn h_step_hyp_53436
  refine h_step_hyp_19934 Y C (A.π ∘ ι) hC h_cont_hyp_76 hmaps absDef_164 ?_
  obtain ⟨k, β, e, σ, r, h_mem_hyp_1056⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_324 Y C hC.1
  have h_step_hyp_44144 := ((val_fld_4028 n X U hU).2 1 Y C (A.π ∘ ι) hC.1 h_cont_hyp_76 hmaps absDef_164).1
  have hφc : ContinuousOn (θ ∘ (A.π ∘ ι)) C.Ω :=
    (cont_prop_lem_56 witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem hU hθ).comp h_cont_hyp_76 hmaps
  have hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(θ ∘ (A.π ∘ ι)) (σ i s)| ≤ c := by
    intro i
    have h_eq_hyp_9576 := h_step_hyp_44144 (σ i) (core_arithmetic_prop_lem_1286 h_mem_hyp_1056 i)
    obtain ⟨a, c, hc⟩ := ((val_fld_4028 n X U hU).1 _ h_eq_hyp_9576).2.2 θ hθ
    have hmono := diff_det_eq_of_matrix_lem_6 _ a h_eq_hyp_9576 ⟨c, hc⟩
    have ha : a = 0 := by
      obtain ⟨-, -, hσ, -⟩ := id h_mem_hyp_1056
      obtain ⟨he, -, hcont, hmem⟩ := hσ i
      have h_step_hyp_47216 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ e i < r := by
        have h0 : {ρ : ℝ | ρ ^ e i < r} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt (continuous_pow _) continuous_const).mem_nhds (by simp [zero_pow he.ne', h_mem_hyp_1056.1])
        exact nhdsWithin_le_nhds h0
      obtain ⟨ρ, hρ, hρr, h_lt_hyp_894⟩ := (hmono.and (h_step_hyp_47216.and self_mem_nhdsWithin)).exists
      have h_step_hyp_41202 : ∀ t, circleMap 0 ρ t ∈ IsNormAbsNeZeroPred2 (e i) r := fun t =>
        ⟨circleMap_ne_center (ne_of_gt h_lt_hyp_894), by rwa [norm_circleMap_zero, abs_of_pos h_lt_hyp_894]⟩
      have hγ : ContinuousOn (fun t => ι (σ i (circleMap 0 ρ t))) (Icc 0 (2 * Real.pi)) :=
        h_step_hyp_53436.comp (hcont.comp (continuous_circleMap 0 ρ).continuousOn fun t _ => h_step_hyp_41202 t)
          fun t _ => (hmem _ (h_step_hyp_41202 t)).1
      have hper : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      exact (hρ _ hγ (fun t _ => rfl) 1 (by simp only [one_smul, hper])).mp rfl
    refine ⟨c, hc.mono fun s hs => ?_⟩
    simpa [ha] using hs
  obtain ⟨M, hM⟩ := matrix_linear_exists_of_cont_abs_lem hC.1 (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem 1 Y C hC.1).1 h_mem_hyp_1056 hφc hb
  exact ⟨M, fun y hy => by simpa using hM y hy⟩

end Arithmetic2.MilnorWood.WittSubspaceNs138
