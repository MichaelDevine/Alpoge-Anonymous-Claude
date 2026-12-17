import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralComplexEq
import Proofs.Measure.MeasureMvpolyMatrix19
import Proofs.Measure.MeasureMvpolyMatrixEq13
import Proofs.Measure.MeasureIntegralComplex2
import Proofs.Measure.MeasureIntegralComplex9

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3546

namespace aux_sym_5167.AuxNs5459


theorem aux_lem_31629 : AuxNs3546 := by
  intro hG h_step_52494 aux_sym_7773 aux_sym_2575 h_step_24630 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_step_44265, h_step_37489, hfr⟩ := MeasureMvpolyNs15.complex_analytic_le_lem aux_sym_7773 h_step_24630 C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, aux_sym_4336⟩ := MeasureMvpolyNs.complex_deriv_le_lem_9 aux_sym_2575 C δ φ ρ T hφ hρ η hη
  have h_step_15572 := (aux_sym_2575 N n C δ φ hφ).2.2.2
  have h_step_3715 := (aux_sym_2575 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_step_44265 hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_step_24225 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_step_12654 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, h_step_16686⟩ := hY.2
  have h_step_11579 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball h_step_37489 ht) z hz).1
  have h_step_33655 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_step_16686 t (ball_subset_ball h_step_37489 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_step_44265
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_step_16686 0 (ball_subset_ball h_step_37489 h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => aux_sym_1459 δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.integralComplexDerivDef_2 δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - aux_sym_1459 δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [h_step_15572 (Y t) (F t) (fun z hz => (h_step_11579 t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), h_step_33655 t ht, (hF t ht).2]
  have h_step_44286 : C.integralComplexDerivDef_2 δ φ X = Real.circleAverage (P 0) 0 1 - aux_sym_1459 δ φ (X 0) (F 0 0) := by
    subst hP
    rw [h_step_15572 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_step_42936 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_step_24225 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact MeasureMvpolyNs.continuous_of_complex_lem_27 h_step_52494 C.toCone δ φ hφ _ Y F
      (fun p hp => (h_step_11579 p.1 (h_step_42936 p hp).1 p.2 (h_step_42936 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_step_42936 p hp).1).1 p.2 (h_step_42936 p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (h_step_42936 p hp).1).1 p.2 (h_step_42936 p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_step_32348 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := MeasureIntegralNs16.of_complex_continuous_lem_4 P s h_step_32348
  have h_step_14816 := MeasureIntegralNs9.of_complex_continuous_lem_9 P s h_step_32348
  have h_step_27049 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_step_32763 := MeasureMvpolyNs.continuous_of_complex_lem_36 aux_sym_2575 C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.integralComplexDerivDef_2 δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - aux_sym_1459 δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_step_24225 ht)
  have h_step_24071 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - aux_sym_1459 δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_step_24071, ?_⟩
  have aux_sym_2202 : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have aux_sym_8385 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_step_21911 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (h_step_11579 _ (hmem u hu) z aux_sym_1439) (aux_sym_8385 u)
    have h_step_33499 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z aux_sym_1439).1 (aux_sym_8385 u)
    have h_step_9491 : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.AuxNs564 (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v aux_sym_6589 => ((hF _ aux_sym_6589).1 z aux_sym_1439).2
    have aux_sym_5952 := MeasureIntegralNs43.le_of_complex_dist_lem_3 hG (fun u => aux_sym_1459 δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η))
      (fun u hu => (h_step_3715 _ _ u (h_step_21911 u hu) (h_step_33499 u hu) (h_step_9491 u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_step_3715 _ _ u (h_step_21911 u hu') (h_step_33499 u hu') (h_step_9491 u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, MeasureMvpolyNs.aux_eq_lem_9692]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply aux_sym_4336 X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at aux_sym_5952 ⊢
    linarith
  have h_step_24149 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) 0 1 :=
    (h_step_27049.add (continuousOn_const.mul (h_step_32763.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_step_14816 h_step_24149 aux_sym_2202
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_step_27049.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 := h_step_32763.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_step_32763.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.aux_sym_198 δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.aux_sym_198 δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_step_44286]
  linarith

end aux_sym_5167.AuxNs5459
