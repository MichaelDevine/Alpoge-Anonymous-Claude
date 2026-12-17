import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

open Metric Filter Topology Set

theorem aux_lem_31765 : auxDef_5067 := by
  intro hk hdiag n Y _ _ C F hC hF
  have := hC.t2
  have := hC.second
  have hG := hk.germ n Y C hC
  have hr : ∀ x ∈ C.aux_sym_94, ∃ r > 0, ∃ b : ℝ, (∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) r) ∧
      ∀ z ∈ ball (C.p x) r, ‖F k (C.sec x z)‖ ≤ b) ∧
      ∀ ξ ∈ ball (C.p x) r, C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x := by
    intro x hx
    obtain ⟨s, hs, b, hb⟩ := hF x hx
    obtain ⟨t, ht, aux_sym_1270⟩ := Metric.eventually_nhds_iff_ball.1 (hG.eventually_nhds_fld x hx)
    refine ⟨min s t, lt_min hs ht, b, ?_, ?_⟩
    · filter_upwards [hb] with k h_step_3248
      exact ⟨h_step_3248.1.mono (ball_subset_ball (min_le_left _ _)),
        fun z hz => h_step_3248.2 z (ball_subset_ball (min_le_left _ _) hz)⟩
    · intro ξ hξ
      exact (aux_sym_1270 ξ (ball_subset_ball (min_le_right _ _) hξ)).2.2
  choose! r hr0 b hb h_step_6366 using hr
  let W : C.aux_sym_94 → Set Y := fun x =>
    interior {y | C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x)}
  have h_step_51250 : ∀ x, IsOpen (W x) := fun x => isOpen_interior
  have h_step_676 : ∀ x : C.aux_sym_94, (x : Y) ∈ W x := by
    rintro ⟨x, hx⟩
    show x ∈ interior {y | C.sec x (C.p y) = y ∧ C.p y ∈ ball (C.p x) (r x)}
    rw [mem_interior_iff_mem_nhds]
    have h2 : ∀ᶠ y in 𝓝 x, C.p y ∈ ball (C.p x) (r x) :=
      hC.cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr0 x hx)))
    exact (hC.sec x hx).2.and h2
  obtain ⟨T, h_step_13241, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W h_step_51250
  have hcov : ∀ y ∈ C.aux_sym_94, ∃ x ∈ T,
      C.sec (x : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (x : Y)) (r x) := by
    intro y hy
    have hyU : y ∈ ⋃ x ∈ T, W x := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨y, hy⟩, h_step_676 ⟨y, hy⟩⟩
    obtain ⟨x, h_step_14262, hyx⟩ := mem_iUnion₂.1 hyU
    have hy' : y ∈ {y' | C.sec (x : Y) (C.p y') = y' ∧ C.p y' ∈ ball (C.p (x : Y)) (r x)} :=
      interior_subset hyx
    exact ⟨x, h_step_14262, hy'⟩
  rcases C.aux_sym_94.eq_empty_or_nonempty with hE | ⟨aux_sym_3129, hy0⟩
  · refine ⟨0, id, strictMono_id, fun x hx => ?_, fun x hx => ?_⟩ <;> simp [hE] at hx
  obtain ⟨x0, h_step_14931, -⟩ := hcov aux_sym_3129 hy0
  obtain ⟨e, he⟩ := h_step_13241.exists_eq_range ⟨x0, h_step_14931⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun i ν => ∃ g : AuxNs5459.AuxStruct22 n → ℂ,
    DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
      Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ))
  have aux_sym_5024 : ∀ (i : ℕ) (ν : ℕ → ℕ), StrictMono ν → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P i (ν ∘ ρ) := by
    intro i ν hν
    have hci : (e i : Y) ∈ C.aux_sym_94 := (e i).2
    obtain ⟨g, σ, hσ, hgd, hgt⟩ := ((hk.aux_sym_5811 n _ isOpen_ball).2
      (fun k => F (ν k) ∘ C.sec (e i : Y)) (by
        intro y hy
        refine ⟨r (e i) - dist y (C.p (e i : Y)), sub_pos.2 hy, b (e i), ?_⟩
        have hsub : ball y (r (e i) - dist y (C.p (e i : Y))) ⊆ ball (C.p (e i : Y)) (r (e i)) :=
          ball_subset_ball' (by linarith)
        filter_upwards [hν.tendsto_atTop.eventually (hb (e i) hci)] with k h_step_3248
        exact ⟨h_step_3248.1.mono hsub, fun z hz => h_step_3248.2 z (hsub hz)⟩))
    exact ⟨σ, hσ, g, hgd, fun ξ hξ => hgt.tendsto_at hξ⟩
  have h_step_38448 : ∀ i (ν ν' ρ : ℕ → ℕ), P i ν → Tendsto ρ atTop atTop → ν' =ᶠ[atTop] ν ∘ ρ →
      P i ν' := by
    rintro i ν ν' ρ ⟨g, hgd, hgt⟩ hρ h_step_48621
    refine ⟨g, hgd, fun ξ hξ => ((hgt ξ hξ).comp hρ).congr' ?_⟩
    filter_upwards [h_step_48621] with k h_step_3248
    show F (ν (ρ k)) _ = F (ν' k) _
    rw [h_step_3248]; rfl
  obtain ⟨ν, hν, hP⟩ := hdiag P aux_sym_5024 h_step_38448
  have hP' : ∀ i, ∃ g : AuxNs5459.AuxStruct22 n → ℂ,
      DifferentiableOn ℂ g (ball (C.p (e i : Y)) (r (e i))) ∧ ∀ ξ ∈ ball (C.p (e i : Y)) (r (e i)),
        Tendsto (fun k => F (ν k) (C.sec (e i : Y) ξ)) atTop (𝓝 (g ξ)) := hP
  choose g hgd hgt using hP'
  have hcov' : ∀ y ∈ C.aux_sym_94, ∃ i,
      C.sec (e i : Y) (C.p y) = y ∧ C.p y ∈ ball (C.p (e i : Y)) (r (e i)) := by
    intro y hy
    obtain ⟨x, h_step_14262, h1, h2⟩ := hcov y hy
    rw [he] at h_step_14262
    obtain ⟨i, rfl⟩ := h_step_14262
    exact ⟨i, h1, h2⟩
  refine ⟨fun y => limUnder atTop (fun k => F (ν k) y), ν, hν, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, h1, h2⟩ := hcov' x hx
    have hs := h_step_6366 (e i : Y) (e i).2 (C.p x) h2
    rw [h1] at hs
    have hd : DifferentiableAt ℂ (g i) (C.p x) :=
      (hgd i).differentiableAt (isOpen_ball.mem_nhds h2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hs, isOpen_ball.mem_nhds h2] with ξ hξ h_step_29888
    show limUnder atTop (fun k => F (ν k) (C.sec x ξ)) = g i ξ
    rw [hξ]
    exact (hgt i ξ h_step_29888).limUnder_eq
  · intro y hy
    obtain ⟨i, h1, h2⟩ := hcov' y hy
    have h_step_40749 := hgt i (C.p y) h2
    rw [h1] at h_step_40749
    exact tendsto_nhds_limUnder ⟨_, h_step_40749⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
