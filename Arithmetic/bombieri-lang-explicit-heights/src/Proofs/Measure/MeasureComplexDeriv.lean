import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs443

private lemma filter_of_complex_lem {α : Type} [TopologicalSpace α] {F : ℕ → α → ℂ}
    {f : α → ℂ} {s : Set α} (h : TendstoLocallyUniformlyOn F f atTop s) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) : TendstoLocallyUniformlyOn (fun k => F (τ k)) f atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, aux_sym_398⟩ := h ε hε x hx
  exact ⟨t, ht, hτ.tendsto_atTop.eventually aux_sym_398⟩

private def toAuxStruct22 (z : ℂ) : AuxStruct22 1 := fun _ => z

private lemma continuous_lem_134 : Continuous toAuxStruct22 := continuous_pi fun _ => continuous_id

private lemma complex_deriv_lem_68 : Differentiable ℂ toAuxStruct22 :=
  differentiable_pi.2 fun _ => differentiable_id

private lemma norm_eq_lem_4 (w w' : AuxStruct22 1) : ‖w' - w‖ = ‖w' 0 - w 0‖ := by
  have : ∀ v : AuxStruct22 1, ‖v‖ = ‖v 0‖ := fun v => by
    simp [Pi.norm_def]
  simpa using this (w' - w)

theorem complex_deriv_exists_of_eventually_lem_2 (hH : AuxNs2591) {Ω : Set ℂ} (h_step_54887 : IsOpen Ω)
    (G : ℕ → ℂ → ℂ)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  set p : AuxStruct22 1 → ℂ := fun w => w 0
  have hpc : Continuous p := continuous_apply 0
  have hpd : Differentiable ℂ p := differentiable_apply 0
  have h_step_27742 : IsOpen (p ⁻¹' Ω) := h_step_54887.preimage hpc
  have hball : ∀ (w : AuxStruct22 1) (s : ℝ), MapsTo p (ball w s) (ball (w 0) s) := by
    intro w s w' hw'
    simp only [mem_ball, dist_eq_norm] at hw' ⊢
    rwa [norm_eq_lem_4 w w'] at hw'
  obtain ⟨g, σ, hσ, hgd, hgt⟩ := (hH 1 (p ⁻¹' Ω) h_step_27742).2 (fun k w => G k (w 0)) (by
    intro w hw
    obtain ⟨s, hs, b, aux_sym_398⟩ := hG (w 0) hw
    refine ⟨s, hs, b, aux_sym_398.mono fun k hk => ⟨?_, fun z hz => hk.2 _ (hball w s hz)⟩⟩
    exact hk.1.comp hpd.differentiableOn (hball w s))
  have hmaps : MapsTo toAuxStruct22 Ω (p ⁻¹' Ω) := fun z hz => hz
  refine ⟨g ∘ toAuxStruct22, σ, hσ, hgd.comp complex_deriv_lem_68.differentiableOn hmaps, ?_⟩
  exact hgt.comp toAuxStruct22 hmaps continuous_lem_134.continuousOn

theorem complex_deriv_exists_of_eventually_lem_3 (hH : AuxNs2591) {N : ℕ} {Ω : Set ℂ} (h_step_54887 : IsOpen Ω)
    (G : ℕ → ℂ → AuxStruct22 N)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → AuxStruct22 N) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  have key : ∀ T : Finset (Fin N), ∃ (L : ℂ → AuxStruct22 N) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ i ∈ T,
      DifferentiableOn ℂ (fun z => L z i) Ω ∧
        TendstoLocallyUniformlyOn (fun k z => G (σ k) z i) (fun z => L z i) atTop Ω := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, id, strictMono_id, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨L, σ, hσ, hL⟩ := ih
      obtain ⟨L', τ, hτ, h_step_55262, h_step_12145⟩ := complex_deriv_exists_of_eventually_lem_2 hH h_step_54887
        (fun k z => G (σ k) z a) (by
          intro y hy
          obtain ⟨s, hs, b, aux_sym_398⟩ := hG y hy
          refine ⟨s, hs, b, (hσ.tendsto_atTop.eventually aux_sym_398).mono fun k hk => ⟨?_, fun z hz => ?_⟩⟩
          · exact differentiableOn_pi.1 hk.1 a
          · exact (norm_le_pi_norm (G (σ k) z) a).trans (hk.2 z hz))
      refine ⟨fun z => Function.update (L z) a (L' z), σ ∘ τ, hσ.comp hτ, ?_⟩
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp only [Function.update_self]
        exact ⟨h_step_55262, h_step_12145⟩
      · have h_step_53039 : i ∈ T := by
          rcases Finset.mem_insert.1 hi with h | h
          · exact absurd h hia
          · exact h
        simp only [Function.update_of_ne hia]
        exact ⟨(hL i h_step_53039).1, filter_of_complex_lem (hL i h_step_53039).2 hτ⟩
  obtain ⟨L, σ, hσ, hL⟩ := key Finset.univ
  refine ⟨L, σ, hσ, differentiableOn_pi.2 fun i => (hL i (Finset.mem_univ i)).1, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hi : ∀ i : Fin N, ∃ t ∈ 𝓝[Ω] x, ∀ᶠ n in atTop, ∀ y ∈ t, dist (L y i) (G (σ n) y i) < ε :=
    fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hL i (Finset.mem_univ i)).2 ε hε x hx
  choose t ht aux_sym_398 using hi
  refine ⟨⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
  filter_upwards [Filter.eventually_all.2 aux_sym_398] with n hn y hy
  rw [dist_pi_lt_iff hε]
  exact fun i => hn i y (mem_iInter.1 hy i)

end aux_sym_5167.AuxNs5459.AuxNs443
