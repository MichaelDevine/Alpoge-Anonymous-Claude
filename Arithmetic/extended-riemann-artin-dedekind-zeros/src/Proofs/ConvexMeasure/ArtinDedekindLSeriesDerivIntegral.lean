module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ConvexMeasureNs1766

noncomputable def derivIntegralDef (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖integralDef_42 T (F τ) t‖ ^ 2

theorem convex_measure_le_lem_4350 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ derivIntegralDef T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integrable_eq_lem_12 {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem integrable_norm_abs_eq_lem_2 (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem convex_measure_eq_of_integrable_lem_14 {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    integralDef_42 T (F + H) t = integralDef_42 T F t + integralDef_42 T H t := by
  unfold integralDef_42
  rw [← intervalIntegral.integral_add (integrable_eq_lem_12 hF t)
    (integrable_eq_lem_12 hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem cont_prop_of_integrable_lem {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (integralDef_42 T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (integrable_eq_lem_12 hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (integrable_norm_abs_eq_lem_2 F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem cont_prop_of_integrable_lem_2 {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (derivIntegralDef T F) := by
  show Continuous fun t => ∑ τ : G, ‖integralDef_42 T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((cont_prop_of_integrable_lem (hF τ)).norm.pow 2)

theorem convex_measure_le_of_integrable_lem_2 {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : derivIntegralDef T (P + Q) t ≤ 2 * derivIntegralDef T P t + 2 * derivIntegralDef T Q t := by
  unfold derivIntegralDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : integralDef_42 T ((P + Q) τ) t = integralDef_42 T (P τ) t + integralDef_42 T (Q τ) t :=
    convex_measure_eq_of_integrable_lem_14 (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (integralDef_42 T (P τ) t) (integralDef_42 T (Q τ) t)
  have h2 := norm_nonneg (integralDef_42 T (P τ) t + integralDef_42 T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖integralDef_42 T (P τ) t‖ - ‖integralDef_42 T (Q τ) t‖)]

theorem norm_sum_le_lem_154 (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem measurable_exp_integral_eq_lem (D : ConvexMeasureNs50 sh) (k : D.idx) (δ : ℝ) : Measurable (D.mvpolyPolyIdealDef k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.poly_nat_deg_le_of_diff_norm_lem k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem cont_prop_of_integrable_lem_4 (D : ConvexMeasureNs50 sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.derivDef_2 T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, integralDef_42 T (F (σ * τ)) t * starRingEnd ℂ (integralDef_42 T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (cont_prop_of_integrable_lem (hF _)).mul (Complex.continuous_conj.comp (cont_prop_of_integrable_lem (hH τ))))

theorem norm_sum_le_lem_26 (D : ConvexMeasureNs50 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.derivDef_2 T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(derivIntegralDef T F t) * √(derivIntegralDef T H t)) :=
  norm_sum_le_lem_154 (fun σ => D.coef σ k) (fun τ => integralDef_42 T (F τ) t)
    (fun τ => integralDef_42 T (H τ) t)

theorem convex_measure_eq_of_integrable_lem_6 (D : ConvexMeasureNs50 sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.derivDef_2 T k (F + P) (F + P) t - D.derivDef_2 T k F F t =
      D.derivDef_2 T k F P t + D.derivDef_2 T k P F t + D.derivDef_2 T k P P t := by
  have e : ∀ τ, integralDef_42 T ((F + P) τ) t = integralDef_42 T (F τ) t + integralDef_42 T (P τ) t :=
    fun τ => convex_measure_eq_of_integrable_lem_14 (hF τ) (hP τ) t
  simp only [ConvexMeasureNs50.derivDef_2, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurable_abs_eq_of_integrable_lem (D : ConvexMeasureNs50 sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t :=
  (continuous_abs.measurable.comp (measurable_exp_integral_eq_lem D k δ)).mul (cont_prop_of_integrable_lem_2 hF).measurable

theorem abs_integral_ne_lem_2 (D : ConvexMeasureNs50 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.normAbsSumDef T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrable_abs_eq_lem_14 (D : ConvexMeasureNs50 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.normAbsSumDef T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t :=
  ⟨(measurable_abs_eq_of_integrable_lem D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _))).2
      (lt_top_iff_ne_top.2 (abs_integral_ne_lem_2 D h k))⟩

theorem abs_sum_eq_of_integrable_lem (D : ConvexMeasureNs50 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.normAbsSumDef T δ F ≠ ⊤) :
    (D.normAbsSumDef T δ F).toReal = ∑ k, ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => abs_integral_ne_lem_2 D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _))
    (measurable_abs_eq_of_integrable_lem D k δ hF).aestronglyMeasurable).symm

theorem integrable_eq_lem_104 (D : ConvexMeasureNs50 sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.normAbsSumDef T δ F ≠ ⊤) :
    Integrable fun t => D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k F F t).re := by
  refine Integrable.mono' ((integrable_abs_eq_lem_14 D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((measurable_exp_integral_eq_lem D k δ).mul
      (Complex.measurable_re.comp (cont_prop_of_integrable_lem_4 D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := norm_sum_le_lem_26 D T k F F t
    rw [Real.mul_self_sqrt (convex_measure_le_lem_4350 _ _ _)] at h1
    calc |D.mvpolyPolyIdealDef k δ t| * |(D.derivDef_2 T k F F t).re|
        ≤ |D.mvpolyPolyIdealDef k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * derivIntegralDef T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) := by ring

theorem integrable_abs_eq_lem_8 (D : ConvexMeasureNs50 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_ne_hyp_228 : D.normAbsSumDef T δ F ≠ ⊤) (h_eq_hyp_3170 : D.normAbsSumDef T δ P ≠ ⊤) :
    Integrable fun t => |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t)) := by
  refine Integrable.mono' ((integrable_abs_eq_lem_14 D hF h_ne_hyp_228 k).add (integrable_abs_eq_lem_14 D hP h_eq_hyp_3170 k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (measurable_exp_integral_eq_lem D k δ)).mul
      ((cont_prop_of_integrable_lem_2 hF).sqrt.mul (cont_prop_of_integrable_lem_2 hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))‖ ≤
      |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t + |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t
    have a := Real.sqrt_nonneg (derivIntegralDef T F t)
    have b := Real.sqrt_nonneg (derivIntegralDef T P t)
    have ha := Real.mul_self_sqrt (convex_measure_le_lem_4350 T F t)
    have hb := Real.mul_self_sqrt (convex_measure_le_lem_4350 T P t)
    have hw := abs_nonneg (D.mvpolyPolyIdealDef k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(derivIntegralDef T F t) * √(derivIntegralDef T P t) ≤ derivIntegralDef T F t + derivIntegralDef T P t := by
      nlinarith [sq_nonneg (√(derivIntegralDef T F t) - √(derivIntegralDef T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem norm_abs_le_of_integrable_lem (D : ConvexMeasureNs50 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k (F + P) (F + P) t).re -
        D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))) +
        |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) := by
  rw [← mul_sub, ← Complex.sub_re, convex_measure_eq_of_integrable_lem_6 D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := norm_sum_le_lem_26 D T k F P t
  have h2 := norm_sum_le_lem_26 D T k P F t
  have h3 := norm_sum_le_lem_26 D T k P P t
  have h_eq_hyp_7050 : √(derivIntegralDef T P t) * √(derivIntegralDef T P t) = derivIntegralDef T P t :=
    Real.mul_self_sqrt (convex_measure_le_lem_4350 _ _ _)
  have core_arithmetic_eq_of_has_deriv_lem_2 : |(D.derivDef_2 T k F P t + D.derivDef_2 T k P F t + D.derivDef_2 T k P P t).re| ≤
      ‖D.derivDef_2 T k F P t‖ + ‖D.derivDef_2 T k P F t‖ + ‖D.derivDef_2 T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.mvpolyPolyIdealDef k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(derivIntegralDef T P t) * √(derivIntegralDef T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(derivIntegralDef T P t) * √(derivIntegralDef T P t))) :=
        mul_le_mul_of_nonneg_left (core_arithmetic_eq_of_has_deriv_lem_2.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [h_eq_hyp_7050]; ring

theorem abs_integral_le_of_integrable_lem_2 (D : ConvexMeasureNs50 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_ne_hyp_228 : D.normAbsSumDef T δ F ≠ ⊤) (h_eq_hyp_3170 : D.normAbsSumDef T δ P ≠ ⊤) :
    ∫ t, |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t)) ≤
      √(∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) * √(∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) := by
  have h_step_hyp_52440 : ∀ t, 0 ≤ |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t :=
    fun t => mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _)
  have IsPrimeCardLePred : ∀ t, 0 ≤ |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t :=
    fun t => mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _)
  have hfg : ∀ t, |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t)) =
      √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) * √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))
        = (√|D.mvpolyPolyIdealDef k δ t| * √|D.mvpolyPolyIdealDef k δ t|) * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_abs_eq_of_integrable_lem D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrable_abs_eq_lem_14 D hF h_ne_hyp_228 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (h_step_hyp_52440 t)).symm)
  have matrix_linear_mem_lem_2048 : MemLp (fun t => √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_abs_eq_of_integrable_lem D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrable_abs_eq_lem_14 D hP h_eq_hyp_3170 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (IsPrimeCardLePred t)).symm)
  have e1 : ∫ t, √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) ^ (2 : ℝ) =
      ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (h_step_hyp_52440 t)])
  have e2 : ∫ t, √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) ^ (2 : ℝ) =
      ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (IsPrimeCardLePred t)])
  calc ∫ t, |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))
      = ∫ t, √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) * √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF matrix_linear_mem_lem_2048
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end ConvexMeasureNs1766

open ConvexMeasureNs1766 in
theorem ConvexMeasureNs50.convex_measure_le_of_integrable_lem (D : ConvexMeasureNs50 sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.normAbsSumDef T δ (P + Q) ≤ 2 * D.normAbsSumDef T δ P + 2 * D.normAbsSumDef T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurable_abs_eq_of_integrable_lem D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurable_abs_eq_of_integrable_lem D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurable_abs_eq_of_integrable_lem D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t := mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _)
    have hz : 0 ≤ |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T Q t := mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (convex_measure_le_of_integrable_lem_2 hP hQ t) (abs_nonneg (D.mvpolyPolyIdealDef k δ t))
    calc ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) +
            2 * (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.normAbsSumDef T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open ConvexMeasureNs1766 in
theorem ConvexMeasureNs50.abs_le_of_integrable_lem_2 (D : ConvexMeasureNs50 sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_ne_hyp_228 : D.normAbsSumDef T δ F ≠ ⊤) (h_eq_hyp_3170 : D.normAbsSumDef T δ P ≠ ⊤) :
    |D.sumIntegralDef_8 T δ (F + P) - D.sumIntegralDef_8 T δ F| ≤
      D.normSumDef_6 * (2 * √((D.normAbsSumDef T δ F).toReal * (D.normAbsSumDef T δ P).toReal) +
        (D.normAbsSumDef T δ P).toReal) := by
  have h_step_hyp_12104 : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have h_step_hyp_12764 : D.normAbsSumDef T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_ne_hyp_228,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_eq_hyp_3170⟩) (D.convex_measure_le_of_integrable_lem hF hP)
  have diff : D.sumIntegralDef_8 T δ (F + P) - D.sumIntegralDef_8 T δ F =
      ∑ k, ∫ t, (D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k (F + P) (F + P) t).re -
        D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k F F t).re) := by
    unfold ConvexMeasureNs50.sumIntegralDef_8
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrable_eq_lem_104 D k h_step_hyp_12104 h_step_hyp_12764) (integrable_eq_lem_104 D k hF h_ne_hyp_228)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (convex_measure_le_lem_4350 _ _ _)
  have complex_analytic_le_lem_14 : ∀ k, ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t ≤ (D.normAbsSumDef T δ F).toReal := by
    intro k
    rw [abs_sum_eq_of_integrable_lem D hF h_ne_hyp_228]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have h_step_hyp_46382 : ∀ k, ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t ≤ (D.normAbsSumDef T δ P).toReal := by
    intro k
    rw [abs_sum_eq_of_integrable_lem D hP h_eq_hyp_3170]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, ConvexMeasureNs50.normSumDef_6, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrable_abs_eq_lem_8 D k hF hP h_ne_hyp_228 h_eq_hyp_3170
  have hw := integrable_abs_eq_lem_14 D hP h_eq_hyp_3170 k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))) +
        |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k (F + P) (F + P) t).re -
        D.mvpolyPolyIdealDef k δ t * (D.derivDef_2 T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))) +
            |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => norm_abs_le_of_integrable_lem D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.mvpolyPolyIdealDef k δ t| * (√(derivIntegralDef T F t) * √(derivIntegralDef T P t))) +
            ∫ t, |D.mvpolyPolyIdealDef k δ t| * derivIntegralDef T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.normAbsSumDef T δ F).toReal * √(D.normAbsSumDef T δ P).toReal) +
            (D.normAbsSumDef T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (h_step_hyp_46382 k)) hA
        exact (abs_integral_le_of_integrable_lem_2 D k hF hP h_ne_hyp_228 h_eq_hyp_3170).trans (mul_le_mul (Real.sqrt_le_sqrt (complex_analytic_le_lem_14 k))
          (Real.sqrt_le_sqrt (h_step_hyp_46382 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ArtinDedekindLSeries
