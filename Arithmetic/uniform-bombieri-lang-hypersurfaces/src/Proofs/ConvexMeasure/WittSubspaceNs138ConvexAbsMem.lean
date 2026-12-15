import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2)

variable {n : ℕ}

private lemma convex_abs_mem_lem {O : Set (Space2 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : Space2 n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have matrixLinearDef_1242 : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage matrixLinearDef_1242

private lemma convex_measure_eventually_of_diff_on_diff_lem {O : Set (Space2 n)} {h : Space2 n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : Space2 n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨h_lt_hyp_576, hLc⟩ := convex_abs_mem_lem hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd h_lt_hyp_576
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma tendsto_ne_lem (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma convex_measure_prop_of_diff_on_diff_lem_6 (hPL : ContConvexStruct) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : Space2 n → X} {O : Set (Space2 n)} {h : Space2 n → ℂ}
    (hπ : Order.MatrixLinearNs54 G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_step_hyp_41202 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      AbelianHeightsNs166 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space2 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : Space2 n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨h_lt_hyp_576, hLc⟩ := convex_abs_mem_lem hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ h_lt_hyp_576 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [convex_measure_eventually_of_diff_on_diff_lem hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (h_lt_hyp_576.mem_nhds hl)] with w hw h_ideal_mem_hyp_32
      exact ⟨h_ideal_mem_hyp_32, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have matrix_linear_eq_of_mvpoly_poly_lem_12 := (tendsto_ne_lem l).eventually
        (convex_measure_eventually_of_diff_on_diff_lem hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at matrix_linear_eq_of_mvpoly_poly_lem_12 ⊢
      exact h_step_hyp_41202 _ hl.1 _ matrix_linear_eq_of_mvpoly_poly_lem_12)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, h_eq_hyp_2388, h_le_hyp_8702, h_step_hyp_28554⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, h_eq_hyp_2388, h_le_hyp_8702, h_step_hyp_28554, fun h' => absurd h' hba⟩

private lemma schemes_curves_eq_of_ideal_supp_lem_26 (hPL : ContConvexStruct) (prop_fld_480 : ContAbsStruct) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : Space2 n → X}
    {O : Set (Space2 n)} {h : Space2 n → ℂ} (hπ : Order.MatrixLinearNs54 G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_step_hyp_41202 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      AbelianHeightsNs166 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space2 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : Space2 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose h_step_hyp_36816 h_eq_hyp_2388 h_le_hyp_8702 h_step_hyp_28554 h_step_hyp_2296 using fun p : S => (convex_measure_prop_of_diff_on_diff_lem_6 hPL hπ hO hc hh hx h_step_hyp_41202 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have h_step_hyp_45128 : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : Space2 n) - a) := by fun_prop
  have hcont : Continuous fun p : S => h_step_hyp_36816 p 1 := by
    refine prop_fld_480 S X Z π {q : S × ℂ | a + q.2 • ((q.1 : Space2 n) - a) ∈ S} (fun q => h_step_hyp_36816 q.1 q.2) hcov
      (hSo.preimage h_step_hyp_45128) ?_ (fun p => ⟨by simpa using ha, by simp,
        (convex_measure_prop_of_diff_on_diff_lem_6 hPL hπ hO hc hh hx h_step_hyp_41202 ha p hz).1, h_eq_hyp_2388 p⟩)
      (continuous_const.congr fun p => (h_le_hyp_8702 p).symm)
    exact (hx.comp h_step_hyp_45128.continuousOn fun q hq => hq).congr fun q _ => h_step_hyp_28554 q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then h_step_hyp_36816 ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, h_step_hyp_2296 ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using h_step_hyp_28554 ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem convex_measure_eq_lem_3166 : IsCoreArithmeticEqPred508 := by
  intro hPL prop_fld_480 n X Z G _ _ _ _ π x O h hπ hO hc hh hx h_step_hyp_41202
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (convex_measure_prop_of_diff_on_diff_lem_6 hPL hπ hO hc hh hx h_step_hyp_41202 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact schemes_curves_eq_of_ideal_supp_lem_26 hPL prop_fld_480 hπ hO hc hh hx h_step_hyp_41202 hζ hz
  have h_step_hyp_15398 : ∃ τ₀ : Space2 n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, h_eq_hyp_2388, -, h_step_hyp_28554⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hPL prop_fld_480 hπ hO hc hh hx h_step_hyp_41202 ha (hsurj a).choose_spec
      exact ⟨τ, h_eq_hyp_2388, h_step_hyp_28554⟩
  obtain ⟨τ₀, h_eq_hyp_2388, h_step_hyp_28554⟩ := h_step_hyp_15398
  refine ⟨Function.update τ₀ ζ z, h_eq_hyp_2388.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact h_step_hyp_28554 ξ

end Arithmetic2.MilnorWood.WittSubspaceNs138
