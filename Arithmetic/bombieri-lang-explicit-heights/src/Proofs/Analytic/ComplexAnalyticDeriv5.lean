import Mathlib
import Proofs.Measure.MeasureIntegralComplex4

noncomputable section

open Metric Complex Set Filter Topology Real

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6444.ComplexAnalyticNs

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6444.MeasureIntegralNs38

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def complexDef_203 (F : ℂ → ℂ → E) (r : ℝ) (k : ℕ) (w : ℂ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • F s w

omit [CompleteSpace E] in
private theorem deriv_of_complex_lem_19 {F : ℂ → ℂ → E} {s w : ℂ}
    (h : DifferentiableAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w)) :
    HasDerivAt (F s) (fderiv ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w) ((0 : ℂ), (1 : ℂ))) w := by
  have h2 : HasDerivAt (fun w' : ℂ => (s, w')) ((0 : ℂ), (1 : ℂ)) w :=
    (hasDerivAt_const w s).prodMk (hasDerivAt_id w)
  exact h.hasFDerivAt.comp_hasDerivAt w h2

omit [CompleteSpace E] in
private theorem complex_analytic_lem {F : ℂ → ℂ → E} {s w : ℂ}
    (h : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, w)) : AnalyticAt ℂ (fun s' => F s' w) s := by
  have := AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun s' : ℂ => (s', w)) h
    (analyticAt_id.prod analyticAt_const)
  exact this

omit [CompleteSpace E] in
private theorem norm_le_of_complex_lem_30 (t : ℂ) (x : E) : ‖(t ^ 3)⁻¹ • (t ^ 3 • x)‖ ≤ ‖x‖ := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [inv_smul_smul₀ (pow_ne_zero 3 ht)]

theorem aux_lem_1574 {F : ℂ → ℂ → E} {r M : ℝ} (hr : 0 < r)
    (hF : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (s, z))
    (hM : ∀ s ∈ closedBall (0 : ℂ) r, ∀ z ∈ closedBall (0 : ℂ) 1, ‖F s z‖ ≤ M) :
    ∃ (W : ℂ → E) (R : ℂ → ℂ → E),
      AnalyticOnNhd ℂ W (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖W z‖ ≤ 4 * M / r ^ 2) ∧
      ∀ t ∈ ball (0 : ℂ) r, AnalyticOnNhd ℂ (R t) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖R t z‖ ≤ 8 * M / r ^ 3 ∧
          F t z = F 0 z + t • deriv (fun s => F s z) 0 + t ^ 2 • W z + t ^ 3 • R t z) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ b : ℝ, (∀ s ∈ closedBall (0 : ℂ) r, ‖deriv (F s) z‖ ≤ b) →
          ‖deriv W z‖ ≤ 4 * b / r ^ 2 ∧ ‖deriv (R t) z‖ ≤ 8 * b / r ^ 3 := by
  set F' : ℂ × ℂ → E := fun p => F p.1 p.2 with hF'
  have aux_sym_4352 : r < 2 * r := by linarith
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) (2 * r)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_thickening_subset_open (isOpen_analyticAt ℂ F')
    (fun p hp => by have := hF p.1 hp.1 p.2 hp.2; rwa [Prod.mk.eta] at this)
  have h_step_42453 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z₀ ∈ closedBall (0 : ℂ) 1, ∀ w, dist w z₀ < δ →
      AnalyticAt ℂ F' (s, w) := by
    intro s hs z₀ hz₀ w hw
    apply hsub
    rw [Metric.mem_thickening_iff]
    exact ⟨(s, z₀), ⟨hs, hz₀⟩, by simpa [Prod.dist_eq, hδ] using hw⟩
  set O : Set ℂ := ⋃ z₀ ∈ closedBall (0 : ℂ) 1, ball z₀ (δ / 2) with hO
  have h_step_23690 : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have h_step_25852 : closedBall (0 : ℂ) 1 ⊆ O := fun z hz => mem_biUnion hz (mem_ball_self (by positivity))
  have h_step_50542 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ O, AnalyticAt ℂ F' (s, w) := by
    intro s hs w hw
    obtain ⟨z₀, hz₀, hw⟩ := mem_iUnion₂.1 hw
    exact h_step_42453 s hs z₀ hz₀ w (by have := mem_ball.1 hw; linarith)
  have h_step_46513 : ∀ s ∈ sphere (0 : ℂ) r, s ∈ closedBall (0 : ℂ) (2 * r) := fun s hs => by
    rw [mem_sphere_zero_iff_norm] at hs; rw [mem_closedBall_zero_iff]; linarith
  have aux_sym_8036 : ∀ s ∈ sphere (0 : ℂ) r, s ≠ 0 := fun s hs => Metric.ne_of_mem_sphere hs hr.ne'
  have hderiv : ∀ k : ℕ, ∀ w₀ ∈ O, HasDerivAt (complexDef_203 F r k)
      ((2 * π * I : ℂ)⁻¹ • ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) w₀) w₀ := by
    intro k w₀ hw₀
    obtain ⟨z₀, hz₀, h_step_16851⟩ := mem_iUnion₂.1 hw₀
    have h_step_17389 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ closedBall w₀ (δ / 4), AnalyticAt ℂ F' (s, w) := by
      intro s hs w hw
      refine h_step_42453 s hs z₀ hz₀ w ?_
      have h1 := mem_closedBall.1 hw
      have h2 := mem_ball.1 h_step_16851
      calc dist w z₀ ≤ dist w w₀ + dist w₀ z₀ := dist_triangle _ _ _
        _ < δ := by linarith
    have hcont : ContinuousOn (fun p : ℂ × ℂ => (p.1 ^ (k + 1))⁻¹ • fderiv ℂ F' p ((0 : ℂ), (1 : ℂ)))
        (sphere (0 : ℂ) r ×ˢ closedBall w₀ (δ / 4)) := by
      intro p hp
      apply ContinuousAt.continuousWithinAt
      have hp' : AnalyticAt ℂ F' p := by
        have := h_step_17389 p.1 (h_step_46513 _ hp.1) p.2 hp.2; rwa [Prod.mk.eta] at this
      refine ContinuousAt.smul ?_ ?_
      · exact (continuousAt_fst.pow _).inv₀ (pow_ne_zero _ (aux_sym_8036 _ hp.1))
      · exact hp'.fderiv.continuousAt.clm_apply continuousAt_const
    obtain ⟨b, hb⟩ := ((isCompact_sphere (0 : ℂ) r).prod
      (isCompact_closedBall w₀ (δ / 4))).exists_bound_of_continuousOn hcont
    have h_step_5480 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ w ∈ closedBall w₀ (δ / 4),
        HasDerivAt (F s) (fderiv ℂ F' (s, w) ((0 : ℂ), (1 : ℂ))) w :=
      fun s hs w hw => deriv_of_complex_lem_19 (h_step_17389 s hs w hw).differentiableAt
    have key := deriv_of_complex_continuous_lem_4 (G := fun s w => (s ^ (k + 1))⁻¹ • F s w)
      (G' := fun s w => (s ^ (k + 1))⁻¹ • fderiv ℂ F' (s, w) ((0 : ℂ), (1 : ℂ))) (r := r) (ε := δ / 4)
      (b := b) (w₀ := w₀) hr.le (by positivity)
      (fun s hs w hw => (h_step_5480 s (h_step_46513 s hs) w (ball_subset_closedBall hw)).const_smul _)
      (fun s hs w hw => hb (s, w) ⟨hs, ball_subset_closedBall hw⟩)
      (fun w hw s hs => by
        apply ContinuousAt.continuousWithinAt
        refine ContinuousAt.smul ?_ ?_
        · exact (continuousAt_id.pow _).inv₀ (pow_ne_zero _ (aux_sym_8036 _ hs))
        · exact (complex_analytic_lem (h_step_17389 s (h_step_46513 s hs) w (ball_subset_closedBall hw))).continuousAt)
      (fun s hs => by
        apply ContinuousAt.continuousWithinAt
        have hp' := h_step_17389 s (h_step_46513 s hs) w₀ (mem_closedBall_self (by positivity))
        refine ContinuousAt.smul ?_ ?_
        · exact (continuousAt_id.pow _).inv₀ (pow_ne_zero _ (aux_sym_8036 _ hs))
        · have hc : ContinuousAt (fun s' : ℂ => (s', w₀)) s :=
            continuousAt_id.prodMk continuousAt_const
          exact (ContinuousAt.comp (g := fderiv ℂ F') (f := fun s' : ℂ => (s', w₀)) (hp'.fderiv.continuousAt) hc).clm_apply
            continuousAt_const)
    have aux_sym_4295 := key.const_smul ((2 * π * I : ℂ)⁻¹)
    have h_step_54194 : (∮ s in C(0, r), (s ^ (k + 1))⁻¹ • fderiv ℂ F' (s, w₀) ((0 : ℂ), (1 : ℂ))) =
        ∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) w₀ := by
      refine circleIntegral.integral_congr hr.le fun s hs => ?_
      rw [(h_step_5480 s (h_step_46513 s hs) w₀ (mem_closedBall_self (by positivity))).deriv]
    rw [h_step_54194] at aux_sym_4295
    exact aux_sym_4295
  have h_step_36567 : ∀ k, AnalyticOnNhd ℂ (complexDef_203 F r k) O := fun k =>
    DifferentiableOn.analyticOnNhd (fun w hw => (hderiv k w hw).differentiableAt.differentiableWithinAt) h_step_23690
  have h_step_23318 : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableOn ℂ (fun s => F s z) (ball 0 (2 * r)) :=
    fun z hz s hs => (complex_analytic_lem (hF s (ball_subset_closedBall hs) z hz)).differentiableAt.differentiableWithinAt
  have hrep : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1,
      complexDef_203 F r k z = complexDef_251 k (fun s => F s z) 0 := fun k z hz =>
    complex_eq_of_deriv_dist_lem hr aux_sym_4352 (h_step_23318 z hz) k
  have h_step_43960 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun s => deriv (F s) z) (ball 0 (2 * r)) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h1 : DifferentiableOn ℂ (fun s => fderiv ℂ F' (s, z) ((0 : ℂ), (1 : ℂ))) (ball 0 (2 * r)) := by
      intro s hs
      have hp := hF s (ball_subset_closedBall hs) z hz'
      have hc : DifferentiableAt ℂ (fun s' : ℂ => (s', z)) s :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact ((DifferentiableAt.comp (g := fderiv ℂ F') s hp.fderiv.differentiableAt hc).clm_apply
        (differentiableAt_const _)).differentiableWithinAt
    refine h1.congr fun s hs => ?_
    exact (deriv_of_complex_lem_19 (hF s (ball_subset_closedBall hs) z hz').differentiableAt).deriv
  have h_step_47096 : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
      (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (k + 1))⁻¹ • deriv (F s) z) =
        complexDef_251 k (fun s => deriv (F s) z) 0 := fun k z hz =>
    complex_eq_of_deriv_dist_lem hr aux_sym_4352 (h_step_43960 z hz) k
  have aux_sym_3753 : ∀ g : ℂ → E, complexDef_251 1 g 0 = deriv g 0 := fun g => by
    show dslope g 0 0 = _
    exact dslope_same _ _
  refine ⟨complexDef_203 F r 2, fun t w => (t ^ 3)⁻¹ • (F t w - complexDef_203 F r 0 w - t • complexDef_203 F r 1 w -
    t ^ 2 • complexDef_203 F r 2 w), (h_step_36567 2).mono h_step_25852, ?_, ?_⟩
  · intro z hz
    rw [hrep 2 z hz]
    calc _ ≤ 2 ^ 2 * M / r ^ 2 := complex_dist_le_of_deriv_lem_3 hr aux_sym_4352 (h_step_23318 z hz) (fun s hs => hM s hs z hz) 2 0
            (mem_closedBall_self hr.le)
      _ = 4 * M / r ^ 2 := by norm_num
  intro t ht
  have htc : t ∈ closedBall (0 : ℂ) (2 * r) := by
    rw [mem_ball_zero_iff] at ht; rw [mem_closedBall_zero_iff]; linarith
  have h_step_55382 : ∀ w ∈ O, HasDerivAt (fun w => (t ^ 3)⁻¹ • (F t w - complexDef_203 F r 0 w -
      t • complexDef_203 F r 1 w - t ^ 2 • complexDef_203 F r 2 w))
      ((t ^ 3)⁻¹ • (deriv (F t) w - (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (0 + 1))⁻¹ • deriv (F s) w) -
        t • (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (1 + 1))⁻¹ • deriv (F s) w) -
        t ^ 2 • (2 * π * I : ℂ)⁻¹ • (∮ s in C(0, r), (s ^ (2 + 1))⁻¹ • deriv (F s) w))) w := by
    intro w hw
    have h_step_14620 : HasDerivAt (F t) (deriv (F t) w) w :=
      (deriv_of_complex_lem_19 (h_step_50542 t htc w hw).differentiableAt).differentiableAt.hasDerivAt
    exact (((h_step_14620.sub (hderiv 0 w hw)).sub ((hderiv 1 w hw).const_smul t)).sub
      ((hderiv 2 w hw).const_smul (t ^ 2))).const_smul ((t ^ 3)⁻¹)
  refine ⟨(DifferentiableOn.analyticOnNhd (fun w hw => (h_step_55382 w hw).differentiableAt.differentiableWithinAt)
    h_step_23690).mono h_step_25852, ?_, ?_⟩
  · intro z hz
    have aux_sym_4200 := eq_of_complex_lem_374 (fun s => F s z) t
    have hdiff : F t z - complexDef_203 F r 0 z - t • complexDef_203 F r 1 z - t ^ 2 • complexDef_203 F r 2 z =
        t ^ 3 • complexDef_251 3 (fun s => F s z) t := by
      rw [hrep 0 z hz, hrep 1 z hz, hrep 2 z hz, aux_sym_4200]
      have h0 : complexDef_251 0 (fun s => F s z) 0 = F 0 z := rfl
      rw [h0]
      abel
    simp only
    rw [hdiff]
    refine ⟨(norm_le_of_complex_lem_30 t _).trans ?_, ?_⟩
    · calc _ ≤ 2 ^ 3 * M / r ^ 3 := complex_dist_le_of_deriv_lem_3 hr aux_sym_4352 (h_step_23318 z hz) (fun s hs => hM s hs z hz) 3 t
            (ball_subset_closedBall ht)
        _ = 8 * M / r ^ 3 := by norm_num
    · by_cases h0 : t = 0
      · subst h0; simp
      · rw [smul_inv_smul₀ (pow_ne_zero 3 h0), hrep 2 z hz, ← aux_sym_3753]
        exact aux_sym_4200
  · intro z hz b hb
    have h_step_27609 := h_step_25852 (ball_subset_closedBall hz)
    have h_step_29025 := fun k => complex_dist_le_of_deriv_lem_3 hr aux_sym_4352 (h_step_43960 z hz) hb k
    constructor
    · rw [(hderiv 2 z h_step_27609).deriv, h_step_47096 2 z hz]
      calc _ ≤ 2 ^ 2 * b / r ^ 2 := h_step_29025 2 0 (mem_closedBall_self hr.le)
        _ = 4 * b / r ^ 2 := by norm_num
    · rw [(h_step_55382 z h_step_27609).deriv, h_step_47096 0 z hz, h_step_47096 1 z hz, h_step_47096 2 z hz]
      have aux_sym_4200 := eq_of_complex_lem_374 (fun s => deriv (F s) z) t
      have hdiff : deriv (F t) z - complexDef_251 0 (fun s => deriv (F s) z) 0 -
          t • complexDef_251 1 (fun s => deriv (F s) z) 0 - t ^ 2 • complexDef_251 2 (fun s => deriv (F s) z) 0 =
          t ^ 3 • complexDef_251 3 (fun s => deriv (F s) z) t := by
        rw [aux_sym_4200]
        have h0 : complexDef_251 0 (fun s => deriv (F s) z) 0 = deriv (F 0) z := rfl
        rw [h0]
        abel
      rw [hdiff]
      refine (norm_le_of_complex_lem_30 t _).trans ?_
      calc _ ≤ 2 ^ 3 * b / r ^ 3 := h_step_29025 3 t (ball_subset_closedBall ht)
        _ = 8 * b / r ^ 3 := by norm_num

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs6444.ComplexAnalyticNs
