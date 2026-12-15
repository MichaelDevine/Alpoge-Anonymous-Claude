import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs980

open Metric

noncomputable section

theorem combinatorics_graph_prop_lem_440 {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : IsDiffOnDiffNormExistsPred μ κ ρ f ζ) : IsDiffOnDiffNormExistsPred μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem combinatorics_graph_prop_lem_98 {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : IsDiffOnDiffNormExistsPred μ κ ρ f ζ) :
    IsDiffOnDiffNormExistsPred μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have matrix_linear_eq_lem_13314 : ∀ l : ℕ, artinGaloisDef_152 l f ζ = artinGaloisDef_152 l f' ζ := fun l => by
    unfold PolynomialRingsNs360.artinGaloisDef_152
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← matrix_linear_eq_lem_13314 l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← matrix_linear_eq_lem_13314 l]
  exact hb t ht

theorem combinatorics_graph_eq_zero_lem_114 {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : artinGaloisDef_152 l f ζ = 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold PolynomialRingsNs360.artinGaloisDef_152
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.iteratedDeriv_eq l]
  simp

theorem combinatorics_graph_le_lem_3162 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : matrixLinearDef_20 μ κ ≤ 1 := by
  unfold matrixLinearDef_20
  have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end PolynomialRingsNs360.A.CombinatoricsGraphNs980

namespace PolynomialRingsNs360.A

open Metric PolynomialRingsNs360.A.CombinatoricsGraphNs980

theorem combinatorics_graph_eq_lem_3534 (h1 : IsDiffOnDiffCompactExistsPred2) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs1548) (hmono : PolynomialRingsNs360.ArtinGaloisStruct352) (h_nat_deg_hyp_74 : PolynomialRingsNs360.MatrixSumStruct4) : IsDiffOnDiffCardExistsPred2 := by
  intro N g m p hg
  obtain ⟨μ, κ, val_fld_256⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set h_mem_hyp_2270 := max κ 1 with h_le_hyp_2576
  have h_le_hyp_2326 : 1 ≤ h_mem_hyp_2270 := le_max_right _ _
  obtain ⟨PolynomialRingsNs2174, h_le_hyp_4848⟩ := core_arithmetic_eq_lem_23628 μ h_mem_hyp_2270 m p
  have hθ : 0 < matrixLinearDef_20 μ h_mem_hyp_2270 := matrix_linear_lt_lem_164 μ h_mem_hyp_2270 h_le_hyp_2326
  have h_le_hyp_10488 : matrixLinearDef_20 μ h_mem_hyp_2270 ≤ 1 := combinatorics_graph_le_lem_3162 μ h_mem_hyp_2270 h_le_hyp_2326
  have hε : 0 < matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 8) / 2 := by positivity
  obtain ⟨t, primeSpectrumIdealPrimeDef, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * PolynomialRingsNs2174, ?_⟩
  intro ι _ J _ c w r η hι matrix_eq_zero_lem_168 hc coeff_ne_zero_of_val_lem hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070
  let e := htf.toFinset.equivFin
  let matrix_linear_eq_lem_3254 : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have h_mem_hyp_3636 : ∀ j, matrix_linear_eq_lem_3254 j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    primeSpectrumIdealPrimeDef (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, CoreArithmeticNs1474 c r η (ball (matrix_linear_eq_lem_3254 j) (matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 8) / 2))
      (PolynomialRingsNs2174 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have h_step_hyp_21172 := h_mem_hyp_3636 j
    rw [mem_closedBall] at h_step_hyp_21172
    have h_step_hyp_38568 : ball (matrix_linear_eq_lem_3254 j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply h_le_hyp_4848 ι J c (matrix_linear_eq_lem_3254 j) (1 / 8) r η hι matrix_eq_zero_lem_168 (by norm_num) ?_ ?_ hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have h_mem_hyp_1702 : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (matrix_linear_eq_lem_3254 j) 0
          nlinarith
        have htd := combinatorics_graph_prop_lem_440 (by norm_num) (le_max_left κ 1) (val_fld_256 (w a α) hz ζ h_mem_hyp_1702)
        refine combinatorics_graph_prop_lem_98 isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at h_mem_hyp_1702
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (h_step_hyp_38568 hz')]
        exact hz z (h_step_hyp_38568 hz')
    · intro a
      obtain ⟨α, q, hq, h_ne_zero_hyp_142⟩ := coeff_ne_zero_of_val_lem a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have h_mem_hyp_1702 : matrix_linear_eq_lem_3254 j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, matrix_linear_ne_zero_lem_686, -⟩ := val_fld_256 (w a α) hz (matrix_linear_eq_lem_3254 j) h_mem_hyp_1702
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply matrix_linear_ne_zero_lem_686
      refine combinatorics_graph_eq_zero_lem_114 (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (h_step_hyp_38568 hz')]
      exact core_arithmetic_eq_lem_7230 z hz'
  have hU := h_nat_deg_hyp_74 ι J c r η htf.toFinset.card (fun j => ball (matrix_linear_eq_lem_3254 j) (matrixLinearDef_20 μ h_mem_hyp_2270 * (1 / 8) / 2))
    (fun _ => PolynomialRingsNs2174 * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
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

end PolynomialRingsNs360.A
