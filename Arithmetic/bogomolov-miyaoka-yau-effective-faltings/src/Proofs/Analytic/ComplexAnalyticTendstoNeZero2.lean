import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs5779

private lemma complex_norm_ne_zero_of_eventually_lem {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma tendsto_nhds_lem_180 {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma aux_eq_lem_53 (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma eventually_nhds_eq_of_complex_lem_18 {k d n : ℕ} (Q : AuxNs4706 k d n) (A : AuxStruct14 (AuxNs3805 k (d + 2) n))
    (Ω : Set (AuxNs3805 k (d + 2) n)) (v : Fin k) (hR : Q.AuxNs1591 A Ω v) (h_step_18817 : complexNormDef_15)
    (h_step_32179 : continuousDef_16) (h_step_49374 : complexContinuousDef_2) (y : ℂ → AuxNs3805 k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → AuxNs3673 k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : AuxNs3673.AuxNs6188 (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → AuxNs3805 k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = AuxNs3673.aux_sym_226 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ continuousDef A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, h_step_45297⟩ := complex_norm_ne_zero_of_eventually_lem hH
  obtain ⟨ε, hε, h_step_313⟩ := complex_norm_ne_zero_of_eventually_lem hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(tendsto_nhds_lem_180 hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h_step_37628 hr₀ hrε γ h_step_3152 h_step_356 g hg
  obtain ⟨h_step_20983, h_step_8417, h_step_733⟩ := h_step_37628
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have h_step_46271 : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    h_step_313 _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have h_step_38206 : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have h_step_7790 := (h_step_32179 _ A g).1 _ h_step_38206
  have h_step_26496 := h_step_7790.2 hper (h_step_7790.1 γ h_step_3152 h_step_356 hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [aux_eq_lem_53, h_step_46271]
  have h_step_7884 : continuousDef A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact h_step_26496
  have h_step_3871 := fun θ => h_step_45297 (circleMap 0 ρ θ) (circleMap_ne_center h_step_8417.ne')
    (by rw [norm_circleMap_zero, abs_of_pos h_step_8417]; exact h_step_733)
  have h_step_52168 : ∀ θ, (AuxNs3673.aux_sym_226 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).aux_sym_8606 := fun θ =>
    (((h_step_18817 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center h_step_8417.ne'))).2.1.2
      (h_step_3871 θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have h_step_39849 := h_step_49374 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, h_step_52168 θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ h_step_7884
  · exact ⟨ρ, h_step_20983, _, h_step_39849.1, fun θ => rfl, h_step_39849.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((h_step_3871 w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((h_step_3871 w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := h_step_3871 θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [aux_eq_lem_53, h_step_46271, mul_zero, zero_add]
    exact (hyc 0).2

private lemma aux_eq_zero_lem_873 {X : Type} [TopologicalSpace X] {A : AuxStruct14 X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (h_step_9334 : ∀ x g, x 0 ∈ Ω → P x → continuousDef A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : continuousDef A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := h_step_9334 x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem aux_lem_22561 : auxDef_11347 := by
  intro aux_sym_3265 h_step_18817 h_step_26201 h_step_49374 h_step_42831 h_step_35418 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have h_step_9334 := h_step_42831 k d n Q A Ω v hR u e hu hM.2.2.2.1
  have h_step_6774 := @eventually_nhds_eq_of_complex_lem_18 k d n Q A Ω v hR h_step_18817 aux_sym_3265.aux_sym_1261 h_step_49374 y N e u hy hM
  have aux_sym_3318 : ∀ s, AuxNs3673.aux_sym_226 (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((h_step_18817 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [h_step_6774 h_step_9334] with r hr γ h_step_3152 h_step_356 g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ h_step_3152 h_step_356 g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).AuxNs285
    · obtain ⟨O, hO, h_step_44625⟩ := h_step_26201 k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, h_step_31048⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h_step_8417 h_step_733 θ
        have h_step_32522 : 0 < ρ := h_step_8417
        apply h_step_31048
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos h_step_32522]
        exact h_step_733
      filter_upwards [h_step_6774 (h_step_9334.and hS)] with r hr γ h_step_3152 h_step_356 g hg
      obtain ⟨ρ, ⟨h_step_34418, h_step_49239⟩, x, hx₀, hx, hl⟩ := hr γ h_step_3152 h_step_356 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).AuxNs285
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨aux_eq_zero_lem_873 h_step_34418 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (h_step_44625 x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, aux_sym_3318]
        exact h_step_49239 θ
    · have h_step_52168 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).aux_sym_8606 := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [h_step_6774 (h_step_9334.and (h_step_35418 k d n Q A Ω v hR u hu hM.2.2.1 hn h_step_52168))]
        with r hr γ h_step_3152 h_step_356 g hg
      obtain ⟨ρ, ⟨h_step_34418, h_step_779⟩, x, hx₀, hx, hl⟩ := hr γ h_step_3152 h_step_356 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).AuxNs285
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := aux_eq_zero_lem_873 h_step_34418 hx₀ hx hl
      exact h_step_779 x 1 hx₀ (fun θ => by rw [hx θ, aux_sym_3318]) hl rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
