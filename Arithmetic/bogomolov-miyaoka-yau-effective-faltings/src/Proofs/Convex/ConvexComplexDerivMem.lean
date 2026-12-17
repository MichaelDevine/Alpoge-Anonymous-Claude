import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22)

variable {n : ℕ}

private lemma convex_complex_mem_lem {O : Set (AuxStruct22 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : AuxStruct22 n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have aux_sym_8385 : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage aux_sym_8385

private lemma eventually_nhds_ne_zero_of_convex_lem {O : Set (AuxStruct22 n)} {h : AuxStruct22 n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : AuxStruct22 n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨h_step_15150, hLc⟩ := convex_complex_mem_lem hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd h_step_15150
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma complex_tendsto_ne_lem (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma complex_continuous_ne_zero_of_convex_lem (hPL : convexComplexEventuallyDef) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : AuxStruct22 n → X} {O : Set (AuxStruct22 n)} {h : AuxStruct22 n → ℂ}
    (hπ : Order.AuxNs186 G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_step_36366 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      AuxNs1947 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : AuxStruct22 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : AuxStruct22 n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨h_step_15150, hLc⟩ := convex_complex_mem_lem hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ h_step_15150 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [eventually_nhds_ne_zero_of_convex_lem hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (h_step_15150.mem_nhds hl)] with w hw h_step_18087
      exact ⟨h_step_18087, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have aux_sym_398 := (complex_tendsto_ne_lem l).eventually
        (eventually_nhds_ne_zero_of_convex_lem hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at aux_sym_398 ⊢
      exact h_step_36366 _ hl.1 _ aux_sym_398)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, h_step_13612, h_step_31128, h_step_25239⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, h_step_13612, h_step_31128, h_step_25239, fun h' => absurd h' hba⟩

private lemma aux_lem_20060 (hPL : convexComplexEventuallyDef) (aux_sym_2575 : complexContinuousDef) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : AuxStruct22 n → X}
    {O : Set (AuxStruct22 n)} {h : AuxStruct22 n → ℂ} (hπ : Order.AuxNs186 G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_step_36366 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      AuxNs1947 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : AuxStruct22 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : AuxStruct22 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose h_step_32496 h_step_13612 h_step_31128 h_step_25239 h_step_1968 using fun p : S => (complex_continuous_ne_zero_of_convex_lem hPL hπ hO hc hh hx h_step_36366 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have h_step_39849 : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : AuxStruct22 n) - a) := by fun_prop
  have hcont : Continuous fun p : S => h_step_32496 p 1 := by
    refine aux_sym_2575 S X Z π {q : S × ℂ | a + q.2 • ((q.1 : AuxStruct22 n) - a) ∈ S} (fun q => h_step_32496 q.1 q.2) hcov
      (hSo.preimage h_step_39849) ?_ (fun p => ⟨by simpa using ha, by simp,
        (complex_continuous_ne_zero_of_convex_lem hPL hπ hO hc hh hx h_step_36366 ha p hz).1, h_step_13612 p⟩)
      (continuous_const.congr fun p => (h_step_31128 p).symm)
    exact (hx.comp h_step_39849.continuousOn fun q hq => hq).congr fun q _ => h_step_25239 q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then h_step_32496 ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, h_step_1968 ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using h_step_25239 ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem aux_lem_14015 : auxDef_2448 := by
  intro hPL aux_sym_2575 n X Z G _ _ _ _ π x O h hπ hO hc hh hx h_step_36366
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
      · exact (complex_continuous_ne_zero_of_convex_lem hPL hπ hO hc hh hx h_step_36366 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact aux_lem_20060 hPL aux_sym_2575 hπ hO hc hh hx h_step_36366 hζ hz
  have h_step_13602 : ∃ τ₀ : AuxStruct22 n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, h_step_13612, -, h_step_25239⟩ := aux_lem_20060 hPL aux_sym_2575 hπ hO hc hh hx h_step_36366 ha (hsurj a).choose_spec
      exact ⟨τ, h_step_13612, h_step_25239⟩
  obtain ⟨τ₀, h_step_13612, h_step_25239⟩ := h_step_13602
  refine ⟨Function.update τ₀ ζ z, h_step_13612.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact h_step_25239 ξ

end aux_sym_5167.aux_sym_7962.AuxNs896
