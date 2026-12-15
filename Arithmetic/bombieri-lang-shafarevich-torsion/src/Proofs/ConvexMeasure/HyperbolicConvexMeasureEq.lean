import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2164NormEq374
import Proofs.ComplexAnalytic.ComplexAnalyticNs72ContSum
import Proofs.PolynomialRings.PolynomialRingsNs150ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs882ContEqAbs
import Proofs.ConvexMeasure.ConvexMeasureNs734IntegrableEqCont

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs1092

namespace Arithmetic2.Hyperbolic


theorem convex_measure_eq_lem_7306 : ConvexMeasureNs1092 := by
  intro hG h_eq_hyp_9156 val_fld_4704 prop_fld_480 h_card_hyp_78 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_le_hyp_12318, h_step_hyp_42472, hfr⟩ := ComplexAnalyticNs72.complex_analytic_mem_lem_30 val_fld_4704 h_card_hyp_78 C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, sumDef_264⟩ := PolynomialRingsNs150.deriv_exists_lem_22 prop_fld_480 C δ φ ρ T hφ hρ η hη
  have h_eq_hyp_2702 := (prop_fld_480 N n C δ φ hφ).2.2.2
  have h_eq_hyp_614 := (prop_fld_480 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_le_hyp_12318 hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_lt_hyp_966 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_lt_hyp_476 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, h_step_hyp_18884⟩ := hY.2
  have h_mem_hyp_928 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball h_step_hyp_42472 ht) z hz).1
  have h_mem_hyp_2608 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_step_hyp_18884 t (ball_subset_ball h_step_hyp_42472 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_le_hyp_12318
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_step_hyp_18884 0 (ball_subset_ball h_step_hyp_42472 h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => logDef_16 δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.derivLogNormDef δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - logDef_16 δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [h_eq_hyp_2702 (Y t) (F t) (fun z hz => (h_mem_hyp_928 t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), h_mem_hyp_2608 t ht, (hF t ht).2]
  have h_step_hyp_50048 : C.derivLogNormDef δ φ X = Real.circleAverage (P 0) 0 1 - logDef_16 δ φ (X 0) (F 0 0) := by
    subst hP
    rw [h_eq_hyp_2702 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_mem_hyp_3302 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_lt_hyp_966 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact PolynomialRingsNs150.cont_eq_lem_218 h_eq_hyp_9156 C.toCone δ φ hφ _ Y F
      (fun p hp => (h_mem_hyp_928 p.1 (h_mem_hyp_3302 p hp).1 p.2 (h_mem_hyp_3302 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_mem_hyp_3302 p hp).1).1 p.2 (h_mem_hyp_3302 p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_mem_hyp_3302 p hp).1).1 p.2 (h_mem_hyp_3302 p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_cont_hyp_154 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := ConvexMeasureNs882.integrable_eq_of_cont_abs_lem_2 P s h_cont_hyp_154
  have h_eq_hyp_2580 := ConvexMeasureNs734.integrable_eq_of_cont_abs_lem_4 P s h_cont_hyp_154
  have h_cont_hyp_122 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_eq_hyp_5702 := PolynomialRingsNs150.cont_eq_lem_304 prop_fld_480 C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.derivLogNormDef δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - logDef_16 δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_lt_hyp_966 ht)
  have h_integrable_hyp_68 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - logDef_16 δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_integrable_hyp_68, ?_⟩
  have matrix_linear_exists_lem_288 : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have matrixLinearDef_1242 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_mem_hyp_1758 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (h_mem_hyp_928 _ (hmem u hu) z deriv_card_coeff_prop_lem) (matrixLinearDef_1242 u)
    have h_mem_hyp_2596 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z deriv_card_coeff_prop_lem).1 (matrixLinearDef_1242 u)
    have h_mem_hyp_774 : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.IsFrame (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v core_arithmetic_eq_lem_15176 => ((hF _ core_arithmetic_eq_lem_15176).1 z deriv_card_coeff_prop_lem).2
    have matrix_eq_zero_lem_168 := ConvexMeasureNs2164.convex_measure_le_lem_942 hG (fun u => logDef_16 δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η))
      (fun u hu => (h_eq_hyp_614 _ _ u (h_mem_hyp_1758 u hu) (h_mem_hyp_2596 u hu) (h_mem_hyp_774 u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_eq_hyp_614 _ _ u (h_mem_hyp_1758 u hu') (h_mem_hyp_2596 u hu') (h_mem_hyp_774 u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, PolynomialRingsNs150.convex_measure_eq_lem_4376]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply sumDef_264 X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at matrix_eq_zero_lem_168 ⊢
    linarith
  have h_integrable_hyp_70 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) 0 1 :=
    (h_cont_hyp_122.add (continuousOn_const.mul (h_eq_hyp_5702.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_eq_hyp_2580 h_integrable_hyp_70 matrix_linear_exists_lem_288
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_cont_hyp_122.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 := h_eq_hyp_5702.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_eq_hyp_5702.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.sum_eq_lem_32 δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_step_hyp_50048]
  linarith

end Arithmetic2.Hyperbolic
