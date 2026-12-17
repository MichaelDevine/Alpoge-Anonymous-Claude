import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_eq_lem_13673 {Y : Type} {σ σ' : ℂ → Y} {φ : Y → ℝ} {a b : ℝ}
    (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (ha : complexEventuallyNhdsDef_13 σ φ a) (hb : complexEventuallyNhdsDef_13 σ' φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have aux_sym_5417 := (Real.tendsto_log_nhdsNE_zero.comp hsq).eventually
    (eventually_le_atBot (-(|c| + |c'| + 1) / |a - b|))
  obtain ⟨s, hs1, aux_sym_4074, h_step_49251, h_step_6837⟩ := (hc.and (hc'.and (he.and aux_sym_5417))).exists
  set L := Real.log (‖s‖ ^ 2)
  have hL : L ≤ -(|c| + |c'| + 1) / |a - b| := h_step_6837
  have hab' : |(a - b) * L| ≤ |c| + |c'| := by
    rw [h_step_49251] at hs1
    calc |(a - b) * L| = |(φ (σ' s) - b * L) - (φ (σ' s) - a * L)| := by ring_nf
      _ ≤ |φ (σ' s) - b * L| + |φ (σ' s) - a * L| := abs_sub _ _
      _ ≤ |c| + |c'| := by linarith [le_abs_self c, le_abs_self c']
  have h_step_16886 : L < 0 := hL.trans_lt (div_neg_of_neg_of_pos (by linarith [abs_nonneg c, abs_nonneg c']) hpos)
  rw [abs_mul, abs_of_neg h_step_16886] at hab'
  have : |c| + |c'| + 1 ≤ |a - b| * -L := by
    rw [le_div_iff₀ hpos] at hL
    linarith
  linarith

private theorem of_complex_nhds_lem {X : Type} [TopologicalSpace X] (A : AuxStruct14 X) {σ σ' : ℂ → X}
    {P : A.G → Prop} (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (h : A.AuxNs407 σ P) : A.AuxNs407 σ' P := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 he
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r hr hrε γ hγ hπ g hg
  refine hr γ hγ (fun θ hθ => (hπ θ hθ).trans (hball ⟨?_, ?_⟩).symm) g hg
  · simp [norm_circleMap_zero, abs_of_pos hrε.1, hrε.2]
  · exact circleMap_ne_center hrε.1.ne'

private theorem eventually_nhds_eq_of_complex_lem_10 (aux_sym_6226 : AuxNs3762) {X : Type} [TopologicalSpace X] (A : AuxStruct14 X)
    (j : ℕ) (σ : ℂ → A.AuxNs345 j) (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = (A.proj j ∘ σ) (circleMap 0 r θ)) ∧
      ∃ g ∈ A.N j, γ (2 * Real.pi) = g • γ 0 := by
  have aux_sym_1068 : IsCoveringMap (Quotient.mk'' : A.Z → A.AuxNs345 j) :=
    isCoveringMap_iff_isCoveringMapOn_univ.2 (aux_sym_6226 X A j).2.2.2.1.covering
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hσ
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hpos : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous fun t : unitInterval => σ (circleMap 0 r (2 * Real.pi * t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have : ContinuousAt σ (circleMap 0 r (2 * Real.pi * t)) :=
      hball ⟨by simp [norm_circleMap_zero, abs_of_pos hr.1, hr.2], circleMap_ne_center hr.1.ne'⟩
    exact ContinuousAt.comp (f := fun t : unitInterval => circleMap 0 r (2 * Real.pi * t)) this
      ((continuous_circleMap 0 r).comp (continuous_const.mul continuous_subtype_val)).continuousAt
  let c : C(unitInterval, A.AuxNs345 j) := ⟨_, hcont⟩
  obtain ⟨Γ, hΓ, -⟩ := aux_sym_1068.exists_path_lifts c (c 0).out (Quotient.out_eq _).symm
  have h_step_5971 : ∀ t, (Quotient.mk'' (Γ t) : A.AuxNs345 j) = σ (circleMap 0 r (2 * Real.pi * t)) :=
    fun t => congrFun hΓ t
  refine ⟨fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi))), ?_, ?_, ?_⟩
  · exact (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  · intro θ hθ
    have h_step_23956 : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).2 hθ.2⟩
    show A.proj j (Quotient.mk'' (Γ _)) = _
    rw [h_step_5971, projIcc_of_mem _ h_step_23956]
    simp [mul_div_cancel₀ _ hpos.ne']
  · have e : (Quotient.mk'' (Γ 1) : A.AuxNs345 j) = Quotient.mk'' (Γ 0) := by
      rw [h_step_5971, h_step_5971]
      simpa using congrArg σ (periodic_circleMap 0 r 0)
    obtain ⟨g, hg⟩ := Quotient.exact e
    refine ⟨g, g.2, ?_⟩
    simp only [div_self hpos.ne', zero_div, projIcc_left, projIcc_right]
    exact hg.symm

theorem aux_lem_15228 : auxDef_8306 := by
  intro aux_sym_6226 aux_sym_10410 aux_sym_3858 aux_sym_2700 n N X _ U A T θ a hU hcov hθ aux_sym_6395
  obtain ⟨h, aux_sym_3024, aux_sym_8036, h_step_38998⟩ := aux_sym_3858 n N X U T hU hcov
  have hloc : ∀ γ (h_step_10285 : AuxStruct22 n), ∃ ρ > (0 : ℝ), ∃ mm : (Fin n → ℕ) → A.G,
      h_step_10285 ∈ ball (T γ).c (2 * (T γ).r) → ∀ ζ, auxDef_12769 (T γ) ζ → ζ 0 ∈ ball h_step_10285 ρ →
        A.AuxNs407 ((T γ).ι ∘ ζ) (IsConj (mm fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0)) := by
    intro γ h_step_10285
    by_cases hz : h_step_10285 ∈ ball (T γ).c (2 * (T γ).r)
    · obtain ⟨ρ, hρ, mm, hmm⟩ := aux_sym_2700 n X U A (T γ) θ (a γ) hU (hcov.1 γ) (hθ γ) aux_sym_6395 h_step_10285 hz
      exact ⟨ρ, hρ, mm, fun _ => hmm⟩
    · exact ⟨1, one_pos, fun _ => 1, fun h => absurd h hz⟩
  choose ρ hρ mm hmm using hloc
  have hsub : ∀ γ, ∃ t : Finset (AuxStruct22 n), (∀ x ∈ t, x ∈ closedBall (T γ).c (T γ).r) ∧
      closedBall (T γ).c (T γ).r ⊆ ⋃ x ∈ t, ball x (ρ γ x) := fun γ =>
    (isCompact_closedBall _ _).elim_nhds_subcover _ fun x _ => ball_mem_nhds x (hρ γ x)
  choose t ht h_step_7017 using hsub
  refine ⟨h, aux_sym_3024, aux_sym_8036, fun m => ?_⟩
  let F : Set A.G := {g | g ≠ 1 ∧ ∃ γ, ∃ h_step_10285 ∈ t γ, ∃ v : Fin n → Fin ⌈m⌉₊, g = mm γ h_step_10285 fun i => v i}
  have hF : F.Finite := (Set.finite_range fun p : (γ : Fin N) × (t γ) × (Fin n → Fin ⌈m⌉₊) =>
      mm p.1 p.2.1 fun i => p.2.2 i).subset (by
    rintro g ⟨-, γ, h_step_10285, h_step_48321, v, rfl⟩
    exact ⟨⟨γ, ⟨h_step_10285, h_step_48321⟩, v⟩, rfl⟩)
  have aux_sym_398 : ∀ᶠ j in atTop, ∀ g ∈ F, g ∉ A.N j :=
    (eventually_all_finite hF).2 fun g hg => A.residual.2 g hg.1
  filter_upwards [aux_sym_398] with j hj
  intro σ b hσ hh hb
  by_contra hcon
  obtain ⟨aux_sym_989, aux_sym_4348⟩ := not_or.1 hcon
  replace aux_sym_4348 := lt_of_not_ge aux_sym_4348
  have hpr : IsCoveringMap (A.proj j) := (aux_sym_6226 X A j).2.2.1
  have hτ : U.auxDef_9398 (A.proj j ∘ σ) :=
    ⟨hσ.1.mono fun s hs => ⟨hpr.continuous.continuousAt.comp hs.1, hs.2⟩, hσ.2⟩
  obtain ⟨γ, ζ, hζ, aux_sym_4691, h_step_30629⟩ := h_step_38998 (A.proj j ∘ σ) hτ hh
  obtain ⟨-, h_step_26621⟩ := aux_sym_10410 n X U (T γ) θ (a γ) ζ hU (hcov.1 γ) (hθ γ) hζ
  have hbv := aux_eq_lem_13673 h_step_30629 hb h_step_26621
  obtain ⟨h_step_10285, h_step_25967, h_step_48321⟩ : ∃ h_step_10285 ∈ t γ, ζ 0 ∈ ball h_step_10285 (ρ γ h_step_10285) := by
    simpa using h_step_7017 γ aux_sym_4691
  have aux_sym_7472 : h_step_10285 ∈ ball (T γ).c (2 * (T γ).r) :=
    closedBall_subset_ball (by linarith [(hcov.1 γ).2.1]) (ht γ h_step_10285 h_step_25967)
  have h1 := of_complex_nhds_lem A h_step_30629.symm (hmm γ h_step_10285 aux_sym_7472 ζ hζ h_step_48321)
  have h2 := aux_sym_6395 _ b hτ hb
  have h3 := eventually_nhds_eq_of_complex_lem_10 aux_sym_6226 A j σ (hσ.1.mono fun s hs => hs.1)
  obtain ⟨r, hr1, aux_sym_4352, lift, hlc, h_step_32009, g, h_step_26496, hg⟩ := (h1.and (h2.and h3)).exists
  have c1 := hr1 lift hlc h_step_32009 g hg
  have hg1 : g ≠ 1 := fun e => aux_sym_989 ((aux_sym_4352 lift hlc h_step_32009 g hg).1 e)
  have h_step_12914 : ∀ i, a γ i * analyticOrderNatAt (fun s => ζ s i) 0 < ⌈m⌉₊ := by
    intro i
    have hle : ((a γ i * analyticOrderNatAt (fun s => ζ s i) 0 : ℕ) : ℝ) ≤
        ((∑ k, a γ k * analyticOrderNatAt (fun s => ζ s k) 0 : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k => a γ k * analyticOrderNatAt (fun s => ζ s k) 0)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (hle.trans_lt (by linarith)).trans_le (Nat.le_ceil m)
  have aux_sym_1617 : mm γ h_step_10285 (fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0) ∈ F :=
    ⟨fun e => hg1 (isConj_one_right.1 (e ▸ c1)), γ, h_step_10285, h_step_25967, fun i => ⟨_, h_step_12914 i⟩, rfl⟩
  refine hj _ aux_sym_1617 ?_
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_comm.1 c1)
  rw [← hc]
  exact (A.residual.1 j).1.conj_mem g h_step_26496 c

end aux_sym_5167.aux_sym_7962.AuxNs896
