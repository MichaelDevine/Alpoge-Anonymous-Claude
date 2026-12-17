import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private lemma compact_of_continuous_lem {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] {f : E → B} {s : Set B}
    (hf : IsCoveringMapOn f s) (hc : Continuous f) (hfin : ∀ x ∈ s, (f ⁻¹' {x}).Finite) {D : Set B}
    (hD : IsCompact D) (hDs : D ⊆ s) : IsCompact (f ⁻¹' D) := by
  have key : ∀ x ∈ D, ∃ N ∈ 𝓝 x, IsCompact (f ⁻¹' N) := by
    intro x hx
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x (hDs hx)
    obtain ⟨N, hN, h_step_38269, h_step_16341⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨N, hN, ?_⟩
    have : Finite (f ⁻¹' {x}) := (hfin x (hDs hx)).to_subtype
    have h_step_42975 : IsCompact (Subtype.val ⁻¹' N : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 h_step_38269]
      exact h_step_16341
    have hcomp : IsCompact (Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' N : Set U) ×ˢ univ))) :=
      ((h_step_42975.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert hcomp using 1
    ext e
    constructor
    · intro he
      have heU : e ∈ f ⁻¹' U := h_step_38269 he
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
  choose! N hN h_step_16341 using key
  obtain ⟨t, h_step_13995, hcover⟩ := hD.elim_nhds_subcover N hN
  have hc' : IsCompact (⋃ x ∈ t, f ⁻¹' N x) := t.isCompact_biUnion fun x hx => h_step_16341 x (h_step_13995 x hx)
  refine hc'.of_isClosed_subset (hD.isClosed.preimage hc) ?_
  intro e he
  simpa using hcover he

private lemma le_of_complex_eventually_lem_2 {Y : Type} [TopologicalSpace Y] {C : aux_sym_2191 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hC : C.mvpolyEvalDef_9)
    (hp : ContinuousOn C.p C.Ω) (h_step_13132 : C.mvpolyComplexContinuousDef β e σ r) {φ : Y → ℝ} (hφ : ContinuousOn φ C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ i s)| ≤ c) : ∃ M, ∀ y ∈ C.Ω, φ y ≤ M := by
  unfold aux_sym_2191.mvpolyComplexContinuousDef at h_step_13132
  obtain ⟨hr, hroots, hσ, hcov⟩ := h_step_13132
  have hδ : ∀ i, ∃ δ > (0 : ℝ), ∃ c, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → |φ (σ i s)| ≤ c := by
    intro i
    obtain ⟨c, hc⟩ := hb i
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hc
    exact ⟨δ, hδ, c, fun s hs hsδ => h ⟨mem_ball_zero_iff.2 hsδ, hs⟩⟩
  choose δ h_step_4630 c hc using hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => h.2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < δ i ^ e i :=
    Filter.eventually_all.2 fun i =>
      eventually_of_mem (Ioo_mem_nhdsGT (pow_pos (h_step_4630 i) _)) fun _ h => h.2
  obtain ⟨ρ, h_step_22640, hρr, h_step_733⟩ := ((eventually_mem_nhdsWithin).and (h1.and h2)).exists
  have h_step_22640 : (0 : ℝ) < ρ := h_step_22640
  set D : Set (AuxStruct22 1) :=
    {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖} with hD
  have h_step_3241 : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({ξ : AuxStruct22 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
        {ξ | ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖})
      refine (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp ((continuous_apply 0).sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : AuxStruct22 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 h_step_22640.le)).2 fun j => ?_
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hDs : D ⊆ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} := by
    intro ξ hξ h0
    have h_step_26704 : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have := hξ.2 (ξ 0) (by rwa [← h_step_26704])
    simp only [sub_self, norm_zero] at this
    linarith
  have hfin : ∀ ξ ∈ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0}, (C.Ω.domRestrict C.p ⁻¹' {ξ}).Finite :=
    fun ξ _ => (Set.Finite.preimage Subtype.val_injective.injOn (hC.2.2.2 ξ)).subset
      fun y hy => ⟨y.2, hy⟩
  have hKc := (compact_of_continuous_lem hC.2.2.1
    (continuousOn_iff_continuous_domRestrict.1 hp) hfin h_step_3241 hDs).image continuous_subtype_val
  have h_step_5514 : Subtype.val '' (C.Ω.domRestrict C.p ⁻¹' D) ⊆ C.Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨M₀, h_step_7816⟩ := hKc.bddAbove_image (hφ.mono h_step_5514)
  refine ⟨|M₀| + ∑ i, |c i|, fun y hy => ?_⟩
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases h_step_27721 : C.p y ∈ D
  · have := h_step_7816 ⟨y, ⟨⟨y, hy⟩, h_step_27721, rfl⟩, rfl⟩
    linarith [le_abs_self M₀]
  have h_step_25302 : ρ⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < ρ := by
    by_contra hcon
    push Not at hcon
    exact h_step_27721 ⟨hcon.1, fun b hb => hcon.2 b hb⟩
  have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ h_step_22640 hρr.le
  have hr' : r⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < r := by
    rcases h_step_25302 with h | ⟨b, hb, h⟩
    · exact Or.inl (hinv.trans_lt h)
    · exact Or.inr ⟨b, hb, h.trans hρr⟩
  obtain ⟨⟨i, s⟩, ⟨hs, h_step_34880⟩, -⟩ := hcov y hy hr'
  obtain ⟨-, h_step_19061, -, h_step_31041⟩ := hσ i
  have hpy : C.p y 0 = complexOptionDef_17 (β i) (e i) s := h_step_34880 ▸ (h_step_31041 s hs).2
  have ht : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have h_step_41736 : ‖s‖ ^ e i < ρ := by
    cases hβ : β i with
    | none =>
      have hn : ‖C.p y 0‖ = (‖s‖ ^ e i)⁻¹ := by
        rw [hpy, hβ]
        simp [complexOptionDef_17, norm_inv, norm_pow]
      rcases h_step_25302 with h | ⟨b, hb, h⟩
      · rw [hn] at h
        exact (inv_lt_inv₀ h_step_22640 ht).1 h
      · exfalso
        have h1 := (hroots b hb).1
        have h2 := norm_sub_norm_le (C.p y 0) b
        have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := inv_strictAnti₀ ht hs.2
        rw [hn] at h2
        linarith
    | some b' =>
      have hb' := h_step_19061 b' hβ
      have hn : ‖C.p y 0 - b'‖ = ‖s‖ ^ e i := by
        rw [hpy, hβ]
        simp [complexOptionDef_17, norm_pow]
      rcases h_step_25302 with h | ⟨b, hb, h⟩
      · exfalso
        have h1 := (hroots b' hb').1
        have h2 := norm_sub_norm_le (C.p y 0) b'
        rw [hn] at h2
        linarith [hs.2]
      · by_cases h_step_51704 : b = b'
        · rw [h_step_51704, hn] at h
          exact h
        · exfalso
          have h1 := (hroots b' hb').2 b hb h_step_51704
          have h2 : ‖b - b'‖ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := by
            calc ‖b - b'‖ = ‖(C.p y 0 - b') - (C.p y 0 - b)‖ := by congr 1; ring
              _ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := norm_sub_le _ _
          rw [hn] at h2
          linarith [hs.2]
  have hsδ : ‖s‖ < δ i := by
    by_contra aux_sym_1561
    push Not at aux_sym_1561
    have := pow_le_pow_left₀ (h_step_4630 i).le aux_sym_1561 (e i)
    linarith [h_step_733 i]
  have h_step_22458 := hc i s hs.1 hsδ
  rw [h_step_34880] at h_step_22458
  have := (abs_le.1 h_step_22458).2
  linarith [Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i),
    le_abs_self (c i), abs_nonneg M₀]

private lemma continuous_lem_150 (h_step_16355 : mvpolyComplexDerivDef_4) {n : ℕ} {X : Type} [TopologicalSpace X]
    {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ) : ContinuousOn φ U.Ω := by
  have hcont := (h_step_16355 n X U hU).2.2.2.2.2.1
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hpos⟩ := hB
    have hsq : ContinuousOn (fun x => ∑ i, ‖W i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hcont _ (hW i).1).norm).pow 2
    exact (hsq.log fun x hx => (hpos x hx).1.ne').congr fun x hx => (hpos x hx).2
  | zero => exact continuousOn_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

private lemma of_complex_option_lem_6 {Y : Type} [TopologicalSpace Y] {C : aux_sym_2191 Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (h_step_13132 : C.mvpolyComplexContinuousDef β e σ r)
    (i : Fin k) : C.auxDef_9398 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := h_step_13132
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hlt : IsOpen {s : ℂ | ‖s‖ ^ e i < r} := isOpen_lt (continuous_norm.pow _) continuous_const
  have hopen : IsOpen (complexNormDef_42 (e i) r) := isOpen_ne.inter hlt
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 (e i) r := by
    have h0 : {s : ℂ | ‖s‖ ^ e i < r} ∈ 𝓝 (0 : ℂ) :=
      hlt.mem_nhds (by simp [zero_pow he.ne', hr])
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  refine ⟨aux_sym_398.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  have heq : (fun s => complexOptionDef_17 (β i) (e i) s) =ᶠ[𝓝[≠] 0] fun s => C.p (σ i s) 0 :=
    aux_sym_398.mono fun s hs => (hmem s hs).2.symm
  refine MeromorphicAt.congr ?_ heq
  have aux_sym_5406 : AnalyticAt ℂ (fun s : ℂ => s ^ e i) 0 := by fun_prop
  cases β i with
  | none => exact aux_sym_5406.meromorphicAt.inv
  | some b => exact (analyticAt_const.add aux_sym_5406).meromorphicAt

theorem aux_lem_13493 : auxDef_2320 := by
  intro aux_sym_8186 aux_sym_6718 n X _ U A θ hU hθ aux_sym_6395 h_step_17637 Y _ C ι hC h_step_47313 hmaps aux_sym_3024
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering
  have h_step_13118 : ContinuousOn (A.π ∘ ι) C.Ω := hcov.continuous.comp_continuousOn h_step_47313
  refine h_step_17637 Y C (A.π ∘ ι) hC h_step_13118 hmaps aux_sym_3024 ?_
  obtain ⟨k, β, e, σ, r, h_step_13132⟩ := aux_sym_8186.aux_sym_1207 Y C hC.1
  have h_step_38998 := ((aux_sym_6718 n X U hU).2 1 Y C (A.π ∘ ι) hC.1 h_step_13118 hmaps aux_sym_3024).1
  have hφc : ContinuousOn (θ ∘ (A.π ∘ ι)) C.Ω :=
    (continuous_lem_150 aux_sym_8186.aux_sym_8886 hU hθ).comp h_step_13118 hmaps
  have hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(θ ∘ (A.π ∘ ι)) (σ i s)| ≤ c := by
    intro i
    have h_step_54685 := h_step_38998 (σ i) (of_complex_option_lem_6 h_step_13132 i)
    obtain ⟨a, c, hc⟩ := ((aux_sym_6718 n X U hU).1 _ h_step_54685).2.2 θ hθ
    have hmono := aux_sym_6395 _ a h_step_54685 ⟨c, hc⟩
    have ha : a = 0 := by
      obtain ⟨-, -, hσ, -⟩ := id h_step_13132
      obtain ⟨he, -, hcont, hmem⟩ := hσ i
      have h_step_41736 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ e i < r := by
        have h0 : {ρ : ℝ | ρ ^ e i < r} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt (continuous_pow _) continuous_const).mem_nhds (by simp [zero_pow he.ne', h_step_13132.1])
        exact nhdsWithin_le_nhds h0
      obtain ⟨ρ, hρ, hρr, h_step_22640⟩ := (hmono.and (h_step_41736.and self_mem_nhdsWithin)).exists
      have h_step_36366 : ∀ t, circleMap 0 ρ t ∈ complexNormDef_42 (e i) r := fun t =>
        ⟨circleMap_ne_center (ne_of_gt h_step_22640), by rwa [norm_circleMap_zero, abs_of_pos h_step_22640]⟩
      have hγ : ContinuousOn (fun t => ι (σ i (circleMap 0 ρ t))) (Icc 0 (2 * Real.pi)) :=
        h_step_47313.comp (hcont.comp (continuous_circleMap 0 ρ).continuousOn fun t _ => h_step_36366 t)
          fun t _ => (hmem _ (h_step_36366 t)).1
      have hper : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      exact (hρ _ hγ (fun t _ => rfl) 1 (by simp only [one_smul, hper])).mp rfl
    refine ⟨c, hc.mono fun s hs => ?_⟩
    simpa [ha] using hs
  obtain ⟨M, hM⟩ := le_of_complex_eventually_lem_2 hC.1 (aux_sym_8186.aux_sym_8886 1 Y C hC.1).1 h_step_13132 hφc hb
  exact ⟨M, fun y hy => by simpa using hM y hy⟩

end aux_sym_5167.aux_sym_7962.AuxNs896
