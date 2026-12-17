import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs6252

open Metric

noncomputable section

theorem of_complex_lem_258 {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : aux_sym_2685 μ κ ρ f ζ) : aux_sym_2685 μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖aux_sym_905 l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem of_complex_dist_lem_2 {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : aux_sym_2685 μ κ ρ f ζ) :
    aux_sym_2685 μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have aux_sym_398 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have aux_sym_10452 : ∀ l : ℕ, aux_sym_905 l f ζ = aux_sym_905 l f' ζ := fun l => by
    unfold aux_sym_1422.aux_sym_905
    rw [aux_sym_398.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← aux_sym_10452 l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← aux_sym_10452 l]
  exact hb t ht

theorem eq_zero_of_complex_dist_lem {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : aux_sym_905 l f ζ = 0 := by
  have aux_sym_398 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold aux_sym_1422.aux_sym_905
  rw [aux_sym_398.iteratedDeriv_eq l]
  simp

theorem aux_le_lem_10594 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : aux_sym_153 μ κ ≤ 1 := by
  unfold aux_sym_153
  have h_step_21241 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end aux_sym_1422.A.AuxNs6252

namespace aux_sym_1422.A

open Metric aux_sym_1422.A.AuxNs6252

theorem aux_lem_19127 (h1 : auxDef_7933) (aux_sym_10106 : aux_sym_5345) (hmono : aux_sym_1422.complexDef_323) (h_step_51652 : aux_sym_1422.complexIUnionSumDef) : complexDerivDistDef_22 := by
  intro N g m p hg
  obtain ⟨μ, κ, aux_sym_812⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set h_step_29649 := max κ 1 with h_step_9480
  have h_step_8571 : 1 ≤ h_step_29649 := le_max_right _ _
  obtain ⟨aux_sym_10324, h_step_17493⟩ := aux_sym_10106 μ h_step_29649 m p
  have hθ : 0 < aux_sym_153 μ h_step_29649 := aux_lt_lem_492 μ h_step_29649 h_step_8571
  have h_step_37396 : aux_sym_153 μ h_step_29649 ≤ 1 := aux_le_lem_10594 μ h_step_29649 h_step_8571
  have hε : 0 < aux_sym_153 μ h_step_29649 * (1 / 8) / 2 := by positivity
  obtain ⟨t, aux_sym_1270, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * aux_sym_10324, ?_⟩
  intro ι _ J _ c w r η hι aux_sym_5952 hc aux_sym_8036 hr0 hr1 h_step_25833 h_step_21851
  let e := htf.toFinset.equivFin
  let aux_sym_2728 : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have h_step_46732 : ∀ j, aux_sym_2728 j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    aux_sym_1270 (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, AuxNs2555 c r η (ball (aux_sym_2728 j) (aux_sym_153 μ h_step_29649 * (1 / 8) / 2))
      (aux_sym_10324 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have h_step_18726 := h_step_46732 j
    rw [mem_closedBall] at h_step_18726
    have h_step_34046 : ball (aux_sym_2728 j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply h_step_17493 ι J c (aux_sym_2728 j) (1 / 8) r η hι aux_sym_5952 (by norm_num) ?_ ?_ hr0 hr1 h_step_25833 h_step_21851
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have h_step_21185 : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (aux_sym_2728 j) 0
          nlinarith
        have htd := of_complex_lem_258 (by norm_num) (le_max_left κ 1) (aux_sym_812 (w a α) hz ζ h_step_21185)
        refine of_complex_dist_lem_2 isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at h_step_21185
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_step_34046 hz')]
        exact hz z (h_step_34046 hz')
    · intro a
      obtain ⟨α, q, hq, h_step_4304⟩ := aux_sym_8036 a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have h_step_21185 : aux_sym_2728 j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, aux_sym_8854, -⟩ := aux_sym_812 (w a α) hz (aux_sym_2728 j) h_step_21185
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply aux_sym_8854
      refine eq_zero_of_complex_dist_lem (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_step_34046 hz')]
      exact aux_sym_3246 z hz'
  have hU := h_step_51652 ι J c r η htf.toFinset.card (fun j => ball (aux_sym_2728 j) (aux_sym_153 μ h_step_29649 * (1 / 8) / 2))
    (fun _ => aux_sym_10324 * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end aux_sym_1422.A
