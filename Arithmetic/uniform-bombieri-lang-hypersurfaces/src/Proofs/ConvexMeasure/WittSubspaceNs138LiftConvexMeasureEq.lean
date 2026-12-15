import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Filter Topology Metric
open scoped Convex

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open _root_.Arithmetic2.MilnorWood.Order

private theorem convex_measure_eq_lem_1186 {e d p : ℂ} {σ t u : ℝ} (hd : d ≠ 0) (hσ : σ ≠ 0)
    (hp : p = e + u * (d * (σ + t * Complex.I))) (hpe : p ≠ e) :
    t = σ * ((p - e) / d).im / ((p - e) / d).re := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hpe (by simpa using hp)
  have hw : (p - e) / d = ((u * σ : ℝ) : ℂ) + ((u * t : ℝ) : ℂ) * Complex.I := by
    rw [hp, div_eq_iff hd]
    push_cast
    ring
  rw [hw]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

private theorem convex_measure_prop_of_convex_lem_2 {U C : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hC : C.Countable) : IsPreconnected (U \ C) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨{a}, singleton_subset_iff.2 ha, rfl, rfl, isPreconnected_singleton⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  let tensor_liouville_le_of_abs_lem_4 : ℝ → ℂ := fun t => a + (b - a) * (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  let slope : ℝ → ℂ → ℂ → ℝ := fun σ e p =>
    σ * ((p - e) / (b - a)).im / ((p - e) / (b - a)).re
  have h_step_hyp_23802 : (slope (1 / 2) a '' C ∪ slope (-1 / 2) b '' C).Countable :=
    (hC.image _).union (hC.image _)
  have hopen : IsOpen {t : ℝ | tensor_liouville_le_of_abs_lem_4 t ∈ U} := hU.preimage (by fun_prop)
  have hmid : tensor_liouville_le_of_abs_lem_4 0 ∈ U := by
    have : tensor_liouville_le_of_abs_lem_4 0 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
      simp only [tensor_liouville_le_of_abs_lem_4, Complex.real_smul]
      push_cast
      ring
    rw [this]
    exact hconv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, htU, h_step_hyp_24506⟩ := (h_step_hyp_23802.dense_compl ℝ).inter_open_nonempty _ hopen ⟨0, hmid⟩
  have h_step_hyp_4362 : ∀ (e : ℂ) (σ : ℝ), e ∈ U \ C → σ ≠ 0 → tensor_liouville_le_of_abs_lem_4 t - e = (b - a) * (σ + t * Complex.I) →
      t ∉ slope σ e '' C → [e -[ℝ] tensor_liouville_le_of_abs_lem_4 t] ⊆ U \ C := by
    intro e σ he hσ hdir hnot p hp
    refine ⟨hconv.segment_subset he.1 htU hp, fun h_lt_hyp_808 => hnot ⟨p, h_lt_hyp_808, ?_⟩⟩
    rw [segment_eq_image'] at hp
    obtain ⟨u, -, rfl⟩ := hp
    refine (convex_measure_eq_lem_1186 hd hσ (u := u) ?_ fun hpe => he.2 (by rwa [hpe] at h_lt_hyp_808)).symm
    show e + u • (tensor_liouville_le_of_abs_lem_4 t - e) = _
    rw [Complex.real_smul, hdir]
  have hnot : t ∉ slope (1 / 2) a '' C ∧ t ∉ slope (-1 / 2) b '' C := by
    simpa only [mem_compl_iff, mem_union, not_or] using h_step_hyp_24506
  refine ⟨[a -[ℝ] tensor_liouville_le_of_abs_lem_4 t] ∪ [b -[ℝ] tensor_liouville_le_of_abs_lem_4 t], union_subset ?_ ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (left_mem_segment ℝ _ _), IsPreconnected.union (tensor_liouville_le_of_abs_lem_4 t) (right_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
      (convex_segment _ _).isPreconnected⟩
  · exact h_step_hyp_4362 a _ ha (by norm_num) (by simp only [tensor_liouville_le_of_abs_lem_4]; ring) hnot.1
  · refine h_step_hyp_4362 b _ hb (by norm_num) ?_ hnot.2
    simp only [tensor_liouville_le_of_abs_lem_4]
    push_cast
    ring

private theorem convex_measure_prop_lem_184 {D : Set ℂ}
    (hD : ∀ h ∈ D, ∀ᶠ w in 𝓝[≠] h, w ∉ D) : D.Countable := by
  have : DiscreteTopology D := by
    rw [discreteTopology_subtype_iff]
    intro h hh
    rw [← disjoint_iff, disjoint_principal_right]
    exact hD h hh
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

section Lift

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X}

private theorem convex_measure_mem_of_cont_lem_4 (hP : MatrixLinearNs54 G π univ) {S : Set ℂ} (hS : IsPreconnected S)
    {τ₁ τ₂ : ℂ → Z} (h₁ : ContinuousOn τ₁ S) (h₂ : ContinuousOn τ₂ S)
    (he : ∀ p ∈ S, π (τ₁ p) = π (τ₂ p)) : ∃ g : G, ∀ p ∈ S, g • τ₁ p = τ₂ p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, fun p hp => hp.elim⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ₁ p₀) (τ₂ p₀) (mem_univ _) (he p₀ hp₀).symm
  refine ⟨g, fun p hp => hcov.eqOn_of_comp_eqOn hS ((hP.cont g).comp_continuousOn h₁) h₂
    (fun q hq => ?_) hp₀ hg hp⟩
  simp [hP.inv, he q hq]

private theorem cont_mem_lem_12 (h_step_hyp_10600 : ContStruct2) (hP : MatrixLinearNs54 G π univ) {x : ℂ → X}
    {O W : Set ℂ} (hO : IsOpen O) (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W)
    (hx : ContinuousOn x W) (h_step_hyp_41202 : ∀ h ∈ O \ W, AbelianHeightsNs166 G π (fun s => x (h + s)) (· = 1))
    {h : ℂ} (hh : h ∈ O) :
    ∃ ρ > (0 : ℝ), ball h ρ ⊆ O ∧ ball h ρ \ {h} ⊆ W ∧ ∃ τ : ℂ → Z,
      ContinuousOn τ (ball h ρ ∩ W) ∧ ∀ p ∈ ball h ρ ∩ W, π (τ p) = x p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  obtain ⟨ε, hε, h_mem_hyp_1602⟩ := Metric.isOpen_iff.mp hO h hh
  obtain ⟨δ, hδ, h_lt_hyp_1472⟩ := Metric.mem_nhdsWithin_iff.mp (hdisc h hh)
  by_cases h_log_height_hyp_20 : h ∈ W
  · have hball : ball h δ ⊆ W := fun p hp => by
      by_cases hph : p = h
      · exact hph ▸ h_log_height_hyp_20
      · exact h_lt_hyp_1472 ⟨hp, hph⟩
    obtain ⟨e, he⟩ := hP.surj (x h) (mem_univ _)
    obtain ⟨Φ, h_step_hyp_17968, hΦ⟩ := hcov.isLocalHomeomorph e
    have hxh : ContinuousAt x h := hx.continuousAt (mem_of_superset (ball_mem_nhds h hδ) hball)
    have h_mem_hyp_44 : x h ∈ Φ.target := by rw [← he, hΦ]; exact Φ.map_source h_step_hyp_17968
    obtain ⟨κ, hκ, h_step_hyp_26230⟩ := Metric.mem_nhds_iff.mp (hxh.preimage_mem_nhds (Φ.open_target.mem_nhds h_mem_hyp_44))
    refine ⟨min ε (min δ κ), lt_min hε (lt_min hδ hκ),
      (ball_subset_ball (min_le_left _ _)).trans h_mem_hyp_1602, fun p hp => ?_, fun p => Φ.symm (x p), ?_, ?_⟩
    · exact hball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp.1)
    · refine Φ.continuousOn_symm.comp (hx.mono inter_subset_right) fun p hp => ?_
      exact h_step_hyp_26230 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1)
    · intro p hp
      rw [hΦ]
      exact Φ.right_inv (h_step_hyp_26230 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1))
  · have hmaps : ∀ s ∈ ball (0 : ℂ) (min ε δ) \ {0}, h + s ∈ W := fun s hs => by
      refine h_lt_hyp_1472 ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
        exact lt_of_lt_of_le hs.1 (min_le_right _ _)
      · simpa using hs.2
    obtain ⟨τ₀, h_step_hyp_14144, h_step_hyp_23538⟩ := h_step_hyp_10600 X Z G π (fun s => x (h + s)) (min ε δ) hP
      (hx.comp (continuous_const.add continuous_id).continuousOn hmaps) (h_step_hyp_41202 h ⟨hh, h_log_height_hyp_20⟩)
    have hsub : ∀ p ∈ ball h (min ε δ) ∩ W, p - h ∈ ball (0 : ℂ) (min ε δ) \ {0} := fun p hp => by
      refine ⟨by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hp.1, ?_⟩
      rw [mem_singleton_iff, sub_eq_zero]
      rintro rfl
      exact h_log_height_hyp_20 hp.2
    refine ⟨min ε δ, lt_min hε hδ, (ball_subset_ball (min_le_left _ _)).trans h_mem_hyp_1602,
      fun p hp => h_lt_hyp_1472 ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩, fun p => τ₀ (p - h), ?_, ?_⟩
    · exact h_step_hyp_14144.comp (continuous_sub_right h).continuousOn hsub
    · intro p hp
      simpa using h_step_hyp_23538 (p - h)

private theorem convex_measure_prop_lem_20 (hcc : CoreArithmeticStruct136) (h_step_hyp_10600 : ContStruct2) (hP : MatrixLinearNs54 G π univ)
    {x : ℂ → X} {O W : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O) (h_det_mem_hyp_6 : W ⊆ O)
    (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) (hx : ContinuousOn x W)
    (h_step_hyp_41202 : ∀ h ∈ O \ W, AbelianHeightsNs166 G π (fun s => x (h + s)) (· = 1)) :
    ∃ T : ℂ → Z, ContinuousOn T W ∧ ∀ p ∈ W, π (T p) = x p := by
  classical
  rcases W.eq_empty_or_nonempty with hW | ⟨a₀, ha₀⟩
  · exact ⟨fun p => (hP.surj (x p) (mem_univ _)).choose, by simp [hW], by simp [hW]⟩
  have : Nonempty Z := ⟨(hP.surj (x a₀) (mem_univ _)).choose⟩
  choose! ρ hρ h_step_hyp_55614 h_eq_hyp_3024 τ h_eq_hyp_2388 h_step_hyp_28554 using fun h (hh : h ∈ O) =>
    cont_mem_lem_12 h_step_hyp_10600 hP hO hdisc hx h_step_hyp_41202 hh
  have hconn : ∀ a ∈ O, ∀ b : ℂ, IsPreconnected (ball a (ρ a) ∩ ball b (ρ b) ∩ W) := by
    intro a ha b
    have hC : ((ball a (ρ a) ∩ ball b (ρ b)) \ W).Countable :=
      (countable_singleton a).mono fun p hp => by_contra fun hpa => hp.2 (h_eq_hyp_3024 a ha ⟨hp.1.1, hpa⟩)
    have := convex_measure_prop_of_convex_lem_2 (isOpen_ball.inter isOpen_ball)
      ((convex_ball a (ρ a)).inter (convex_ball b (ρ b))) hC
    rwa [sdiff_sdiff_right_self] at this
  have hK : ∀ a ∈ O, ∀ b ∈ O, ∃ g : G, ∀ p ∈ ball a (ρ a) ∩ ball b (ρ b) ∩ W, g • τ a p = τ b p :=
    fun a ha b hb => convex_measure_mem_of_cont_lem_4 hP (hconn a ha b)
      ((h_eq_hyp_2388 a ha).mono fun p hp => ⟨hp.1.1, hp.2⟩) ((h_eq_hyp_2388 b hb).mono fun p hp => ⟨hp.1.2, hp.2⟩)
      fun p hp => by rw [h_step_hyp_28554 a ha p ⟨hp.1.1, hp.2⟩, h_step_hyp_28554 b hb p ⟨hp.1.2, hp.2⟩]
  choose! K hKs using hK
  have huniq : ∀ (g g' : G) (e : Z), g • e = g' • e → g = g' := fun g g' e IsSumExistsPred28 =>
    (hP.trans e (g' • e) (mem_univ _) (hP.inv _ _)).unique IsSumExistsPred28 rfl
  have hmem : ∀ a ∈ O, ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ ball a (ρ a) → ∃ p ∈ V, p ∈ W :=
    fun a ha V hV coeff_ne_zero_of_val_lem polynomial_rings_le_lem_1622 => by
      obtain ⟨p, hpV, hpa⟩ := (dense_compl_singleton a).inter_open_nonempty V hV coeff_ne_zero_of_val_lem
      exact ⟨p, hpV, h_eq_hyp_3024 a ha ⟨polynomial_rings_le_lem_1622 hpV, hpa⟩⟩
  have h_card_exists_hyp : IsCoreArithmeticNeZeroPred26 (fun a b : O => K a b) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ isOpen_ball (nonempty_ball.2 (hρ a a.2)) subset_rfl
      exact huniq _ 1 (τ a p) (by rw [one_smul]; exact hKs a a.2 a a.2 p ⟨⟨hp, hp⟩, hpW⟩)
    · have h1 : ∀ᶠ b : O in 𝓝 a, (b : ℂ) ∈ ball (a : ℂ) (ρ a) :=
        continuous_subtype_val.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (hρ a a.2)))
      filter_upwards [h1] with b hb
      have h2 : ∀ᶠ c : O in 𝓝 b, (c : ℂ) ∈ ball (a : ℂ) (ρ a) ∩ ball (b : ℂ) (ρ b) :=
        continuous_subtype_val.continuousAt.eventually
          ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hb, mem_ball_self (hρ b b.2)⟩)
      filter_upwards [h2] with c hc
      obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
        ⟨c, hc, mem_ball_self (hρ c c.2)⟩ fun q hq => hq.1.1
      have h_step_hyp_23686 := hKs a a.2 b b.2 p ⟨⟨hp.1.1, hp.1.2⟩, hpW⟩
      have h_eq_hyp_8716 := hKs b b.2 c c.2 p ⟨⟨hp.1.2, hp.2⟩, hpW⟩
      have h_eq_hyp_8748 := hKs a a.2 c c.2 p ⟨⟨hp.1.1, hp.2⟩, hpW⟩
      exact huniq _ _ (τ a p) (by rw [h_eq_hyp_8748, mul_smul, h_step_hyp_23686, h_eq_hyp_8716])
  obtain ⟨t, ht, hnhds⟩ := hcc O G G (fun a b : O => K a b) h_card_exists_hyp
  let := t
  have h_eq_hyp_2094 := h_det_mem_hyp_6 ha₀
  have : SimplyConnectedSpace O := by
    have := hconv.contractibleSpace ⟨a₀, h_eq_hyp_2094⟩
    infer_instance
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    ht.existsUnique_continuousMap_lifts (ContinuousMap.id O) ⟨a₀, h_eq_hyp_2094⟩ (⟨a₀, h_eq_hyp_2094⟩, 1) rfl
  have h_step_hyp_11026 : ∀ b, (F b).1 = b := fun b => congrFun hF b
  have hs : ∀ a : O, ∀ᶠ b in 𝓝 a, (F b).2 = K a b * (F a).2 := by
    intro a
    have hFa : F a = (a, (F a).2) := Prod.ext (h_step_hyp_11026 a) rfl
    have hcont := F.continuous.continuousAt (x := a)
    rw [ContinuousAt, hFa, hnhds] at hcont
    filter_upwards [hcont range_mem_map] with b hb
    obtain ⟨b', hb'⟩ := hb
    have h1 : b' = b := by simpa [h_step_hyp_11026] using congrArg Prod.fst hb'
    subst h1
    simpa [smul_eq_mul] using (congrArg Prod.snd hb').symm
  let T : ℂ → Z := fun p => if hp : p ∈ O then ((F ⟨p, hp⟩).2)⁻¹ • τ p p else τ p p
  have hloc : ∀ h (hh : h ∈ O), ∀ᶠ p in 𝓝 h, p ∈ W → T p = ((F ⟨h, hh⟩).2)⁻¹ • τ h p := by
    intro h hh
    have h1 := hs ⟨h, hh⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_self (hρ h hh))] with p hp hpb hpW
    have h_step_hyp_11210 := h_det_mem_hyp_6 hpW
    have e1 := hp ⟨p, h_step_hyp_11210⟩ rfl
    have e2 := hKs h hh p h_step_hyp_11210 p ⟨⟨hpb, mem_ball_self (hρ p h_step_hyp_11210)⟩, hpW⟩
    simp only [T, h_step_hyp_11210, ↓reduceDIte]
    rw [e1, ← e2, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨T, fun h h_log_height_hyp_20 => ?_, fun p hp => ?_⟩
  · have hh := h_det_mem_hyp_6 h_log_height_hyp_20
    have h_cont_hyp_180 : ContinuousWithinAt (τ h) W h :=
      (h_eq_hyp_2388 h hh h ⟨mem_ball_self (hρ h hh), h_log_height_hyp_20⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds h (hρ h hh))) self_mem_nhdsWithin)
    have hc : ContinuousWithinAt (fun p => ((F ⟨h, hh⟩).2)⁻¹ • τ h p) W h :=
      (hP.cont _).continuousAt.comp_continuousWithinAt h_cont_hyp_180
    refine hc.congr_of_eventuallyEq ?_ ((hloc h hh).self_of_nhds h_log_height_hyp_20)
    filter_upwards [nhdsWithin_le_nhds (hloc h hh), self_mem_nhdsWithin] with p hp hpW using hp hpW
  · simp [T, h_det_mem_hyp_6 hp, hP.inv, h_step_hyp_28554 p (h_det_mem_hyp_6 hp) p ⟨mem_ball_self (hρ p (h_det_mem_hyp_6 hp)), hp⟩]

end Lift

theorem convex_measure_eq_lem_2350 : IsCoreArithmeticEqPred1746 := by
  classical
  intro hcc h_step_hyp_10600 X Z G _ _ _ _ π x O W hP hO hconv h_det_mem_hyp_6 hdisc hx h_step_hyp_41202
  refine ⟨?_, fun w z hz => ?_⟩
  · have hD : (O \ W).Countable := convex_measure_prop_lem_184 fun h hh =>
      (hdisc h hh.1).mono fun w hw h_mem_hyp_2902 => h_mem_hyp_2902.2 hw
    have := convex_measure_prop_of_convex_lem_2 hO hconv hD
    rwa [sdiff_sdiff_cancel_left h_det_mem_hyp_6] at this
  obtain ⟨T, h_mem_hyp_1064, h_mem_hyp_502⟩ := convex_measure_prop_lem_20 hcc h_step_hyp_10600 hP hO hconv h_det_mem_hyp_6 hdisc hx h_step_hyp_41202
  have pick : ∀ s, ∃ e, π e = x s := fun s => hP.surj (x s) (mem_univ _)
  obtain ⟨g, hg⟩ : ∃ g : G, w ∈ W → g • T w = z := by
    by_cases hw : w ∈ W
    · obtain ⟨g, hg, -⟩ := hP.trans (T w) z (mem_univ _) (by rw [hz, h_mem_hyp_502 w hw])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hw⟩
  refine ⟨fun s => if s ∈ W then g • T s else if s = w then z else (pick s).choose, ?_, ?_, ?_⟩
  · refine ((hP.cont g).comp_continuousOn h_mem_hyp_1064).congr fun s hs => ?_
    simp [hs]
  · by_cases hw : w ∈ W
    · simp [hw, hg hw]
    · simp [hw]
  · intro s
    by_cases hs : s ∈ W
    · simp [hs, hP.inv, h_mem_hyp_502 s hs]
    · by_cases h_step_hyp_14074 : s = w
      · subst h_step_hyp_14074; simp [hs, hz]
      · simp [hs, h_step_hyp_14074, (pick s).choose_spec]

end Arithmetic2.MilnorWood.WittSubspaceNs138
