import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma matrix_sum_eq_lem_180 {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma matrix_linear_eq_lem_258 (prop_fld_68 : CoreArithmeticNs2978) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → complexAnalyticDef_90 g') {v : E} (hu : AnalyticAt ℂ u v) (core_arithmetic_eq_lem_15176 : u v ∈ ArtinGaloisNs2080 g')
    (i j : PolynomialRingsNs1822 g') : AnalyticAt ℝ (fun y => IsAbsExistsPred380 (u y) i j) v :=
  ((prop_fld_68 g').2.1 i j (u v) core_arithmetic_eq_lem_15176).comp hu.restrictScalars

theorem matrix_linear_eq_lem_11882 : IsComplexAnalyticEqPred82 := by
  intro prop_fld_68 val_fld_3594 g d e _ _ h S Γ hcov hpc g' X L ⟨polynomial_rings_lt_lem_158, σ, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, h_le_hyp_8228⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have h_mem_hyp_1030 : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [h_le_hyp_8228, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : complexAnalyticDef_90 g' → ℝ, G = fun v => f (IsAbsExistsPred380 v) := ⟨_, rfl⟩
  have h_step_hyp_26470 : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * IsAbsExistsPred380 v i j := fun v => by
    rw [hG]; exact matrix_sum_eq_lem_180 f _
  have hloc : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ polynomial_rings_lt_lem_158).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (matrix_linear_eq_of_mvpoly_poly_lem_12.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball polynomial_rings_lt_lem_158 r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, h_step_hyp_43952⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst h_step_hyp_43952
      have h_eq_hyp_6708 : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.matrix_linear_eq_lem_6810 _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((matrix_linear_eq_lem_258 prop_fld_68 _ h_eq_hyp_6708 (X.matrix_linear_eq_lem_6810 _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => IsAbsExistsPred380 (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := h_mem_hyp_1030 _ (hL z)
        rw [matrix_sum_eq_lem_180] at hz
        simpa [convexMeasureDef_96] using hz
      rw [h0] at hs
      have h_eq_hyp_9734 : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * IsAbsExistsPred380 (X.pr (σ y).1) i j := funext fun y => h_step_hyp_26470 _
      rw [h_eq_hyp_9734]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, G (X.pr (σ w).1) = G (X.pr (σ polynomial_rings_lt_lem_158).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball polynomial_rings_lt_lem_158 r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds polynomial_rings_lt_lem_158 hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have h_mem_hyp_530 : ∀ q ∈ S, AnalyticAt ℝ (fun q : WittSubspaceNs134 g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have h_eq_hyp_9734 : (fun q : WittSubspaceNs134 g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * IsAbsExistsPred380 (X.pr q.2.1) i j := funext fun q => h_step_hyp_26470 _
    have hpq : AnalyticAt ℂ (fun q : WittSubspaceNs134 g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : WittSubspaceNs134 g d e => q.2.1) (g := X.pr) (X.matrix_linear_eq_lem_6810 q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [h_eq_hyp_9734]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (matrix_linear_eq_lem_258 prop_fld_68 _ hpq (X.matrix_linear_eq_lem_6810 q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ polynomial_rings_lt_lem_158).1) := by
    intro q hq
    have hF := val_fld_3594 g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ polynomial_rings_lt_lem_158).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((h_mem_hyp_530 q hq).sub analyticAt_const))
      ⟨polynomial_rings_lt_lem_158, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end MatrixLinearNs2372.MatrixLinearNs1428
