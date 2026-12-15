import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

private lemma norm_ne_zero_lem_38 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma tendsto_eq_lem_354 {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma core_arithmetic_eq_lem_64 (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma core_arithmetic_prop_of_cont_lem_12 {k d n : ℕ} (Q : LinearRecurrenceNs108 k d n) (A : TowerConstants (ConvexMeasureNs1206 k (d + 2) n))
    (Ω : Set (ConvexMeasureNs1206 k (d + 2) n)) (v : Fin k) (hR : Q.CoreArithmeticClosureNs A Ω v) (h_step_hyp_21286 : IsAnalyticNormIffPred)
    (h_step_hyp_36462 : ContStruct6) (h_eq_hyp_8652 : IsContAbsMemPred) (y : ℂ → ConvexMeasureNs1206 k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → LinearRecurrenceNs90 k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : LinearRecurrenceNs90.IsModel (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → ConvexMeasureNs1206 k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = LinearRecurrenceNs90.tensorLiouvilleDef_6 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ IsContExistsPred A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, h_mem_hyp_3498⟩ := norm_ne_zero_lem_38 hH
  obtain ⟨ε, hε, h_step_hyp_400⟩ := norm_ne_zero_lem_38 hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(tendsto_eq_lem_354 hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h_exp_norm_lt_hyp hr₀ hrε γ h_step_hyp_3590 h_mem_hyp_28 g hg
  obtain ⟨h_step_hyp_23688, h_le_hyp_2296, h_le_hyp_186⟩ := h_exp_norm_lt_hyp
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have h_le_hyp_12874 : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    h_step_hyp_400 _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have h_cont_hyp_186 : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have h_eq_hyp_1346 := (h_step_hyp_36462 _ A g).1 _ h_cont_hyp_186
  have h_le_hyp_7400 := h_eq_hyp_1346.2 hper (h_eq_hyp_1346.1 γ h_step_hyp_3590 h_mem_hyp_28 hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [core_arithmetic_eq_lem_64, h_le_hyp_12874]
  have h_le_hyp_2156 : IsContExistsPred A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact h_le_hyp_7400
  have h_ne_zero_hyp_124 := fun θ => h_mem_hyp_3498 (circleMap 0 ρ θ) (circleMap_ne_center h_le_hyp_2296.ne')
    (by rw [norm_circleMap_zero, abs_of_pos h_le_hyp_2296]; exact h_le_hyp_186)
  have h_step_hyp_58940 : ∀ θ, (LinearRecurrenceNs90.tensorLiouvilleDef_6 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).CoreArithmeticNs3170 := fun θ =>
    (((h_step_hyp_21286 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center h_le_hyp_2296.ne'))).2.1.2
      (h_ne_zero_hyp_124 θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have h_step_hyp_45128 := h_eq_hyp_8652 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, h_step_hyp_58940 θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ h_le_hyp_2156
  · exact ⟨ρ, h_step_hyp_23688, _, h_step_hyp_45128.1, fun θ => rfl, h_step_hyp_45128.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((h_ne_zero_hyp_124 w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((h_ne_zero_hyp_124 w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := h_ne_zero_hyp_124 θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [core_arithmetic_eq_lem_64, h_le_hyp_12874, mul_zero, zero_add]
    exact (hyc 0).2

private lemma core_arithmetic_eq_zero_lem_436 {X : Type} [TopologicalSpace X] {A : TowerConstants X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (h_mem_hyp_758 : ∀ x g, x 0 ∈ Ω → P x → IsContExistsPred A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : IsContExistsPred A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := h_mem_hyp_758 x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem core_arithmetic_lt_lem_618 : IsCoreArithmeticEqPred2414 := by
  intro core_arithmetic_eq_lem_7248 h_step_hyp_21286 h_step_hyp_29652 h_eq_hyp_8652 h_step_hyp_48412 h_step_hyp_40140 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have h_mem_hyp_758 := h_step_hyp_48412 k d n Q A Ω v hR u e hu hM.2.2.2.1
  have h_step_hyp_7706 := @core_arithmetic_prop_of_cont_lem_12 k d n Q A Ω v hR h_step_hyp_21286 core_arithmetic_eq_lem_7248.val_fld_586 h_eq_hyp_8652 y N e u hy hM
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ s, LinearRecurrenceNs90.tensorLiouvilleDef_6 (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((h_step_hyp_21286 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [h_step_hyp_7706 h_mem_hyp_758] with r hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).PolynomialRingsNs74
    · obtain ⟨O, hO, h_step_hyp_50426⟩ := h_step_hyp_29652 k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, h_mem_hyp_2402⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h_le_hyp_2296 h_le_hyp_186 θ
        have h_lt_hyp_1318 : 0 < ρ := h_le_hyp_2296
        apply h_mem_hyp_2402
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos h_lt_hyp_1318]
        exact h_le_hyp_186
      filter_upwards [h_step_hyp_7706 (h_mem_hyp_758.and hS)] with r hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
      obtain ⟨ρ, ⟨h_eq_hyp_5982, h_step_hyp_55614⟩, x, hx₀, hx, hl⟩ := hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).PolynomialRingsNs74
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨core_arithmetic_eq_zero_lem_436 h_eq_hyp_5982 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (h_step_hyp_50426 x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, nat_deg_eq_of_mvpoly_poly_lem_12]
        exact h_step_hyp_55614 θ
    · have h_step_hyp_58940 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).CoreArithmeticNs3170 := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [h_step_hyp_7706 (h_mem_hyp_758.and (h_step_hyp_40140 k d n Q A Ω v hR u hu hM.2.2.1 hn h_step_hyp_58940))]
        with r hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
      obtain ⟨ρ, ⟨h_eq_hyp_5982, h_weighted_homog_hyp⟩, x, hx₀, hx, hl⟩ := hr γ h_step_hyp_3590 h_mem_hyp_28 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).PolynomialRingsNs74
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := core_arithmetic_eq_zero_lem_436 h_eq_hyp_5982 hx₀ hx hl
      exact h_weighted_homog_hyp x 1 hx₀ (fun θ => by rw [hx θ, nat_deg_eq_of_mvpoly_poly_lem_12]) hl rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
