module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace MeasurableMeasureNs102

noncomputable def aux_sym_1195 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖integralComplexDef_11 T (F τ) t‖ ^ 2

theorem aux_le_lem_10644 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ aux_sym_1195 T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measure_complex_lem {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem complex_norm_eq_lem_30 (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem eq_of_measure_lem_7 {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    integralComplexDef_11 T (F + H) t = integralComplexDef_11 T F t + integralComplexDef_11 T H t := by
  unfold integralComplexDef_11
  rw [← intervalIntegral.integral_add (measure_complex_lem hF t)
    (measure_complex_lem hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem continuous_of_measure_lem {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (integralComplexDef_11 T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (measure_complex_lem hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (complex_norm_eq_lem_30 F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem continuous_of_measure_lem_2 {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (aux_sym_1195 T F) := by
  show Continuous fun t => ∑ τ : G, ‖integralComplexDef_11 T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((continuous_of_measure_lem (hF τ)).norm.pow 2)

theorem le_of_measure_lem_8 {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : aux_sym_1195 T (P + Q) t ≤ 2 * aux_sym_1195 T P t + 2 * aux_sym_1195 T Q t := by
  unfold aux_sym_1195
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : integralComplexDef_11 T ((P + Q) τ) t = integralComplexDef_11 T (P τ) t + integralComplexDef_11 T (Q τ) t :=
    eq_of_measure_lem_7 (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (integralComplexDef_11 T (P τ) t) (integralComplexDef_11 T (Q τ) t)
  have h2 := norm_nonneg (integralComplexDef_11 T (P τ) t + integralComplexDef_11 T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖integralComplexDef_11 T (P τ) t‖ - ‖integralComplexDef_11 T (Q τ) t‖)]

theorem complex_norm_le_lem_158 (a f h : G → ℂ) :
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

theorem measurable_lem_65 (D : AuxNs208 sh) (k : D.idx) (δ : ℝ) : Measurable (D.aux_sym_257 k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.aux_sym_1562 k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem continuous_lem_76 (D : AuxNs208 sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.aux_sym_71 T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, integralComplexDef_11 T (F (σ * τ)) t * starRingEnd ℂ (integralComplexDef_11 T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (continuous_of_measure_lem (hF _)).mul (Complex.continuous_conj.comp (continuous_of_measure_lem (hH τ))))

theorem norm_sum_le_lem_5 (D : AuxNs208 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.aux_sym_71 T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T H t)) :=
  complex_norm_le_lem_158 (fun σ => D.coef σ k) (fun τ => integralComplexDef_11 T (F τ) t)
    (fun τ => integralComplexDef_11 T (H τ) t)

theorem of_measure_lem (D : AuxNs208 sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.aux_sym_71 T k (F + P) (F + P) t - D.aux_sym_71 T k F F t =
      D.aux_sym_71 T k F P t + D.aux_sym_71 T k P F t + D.aux_sym_71 T k P P t := by
  have e : ∀ τ, integralComplexDef_11 T ((F + P) τ) t = integralComplexDef_11 T (F τ) t + integralComplexDef_11 T (P τ) t :=
    fun τ => eq_of_measure_lem_7 (hF τ) (hP τ) t
  simp only [AuxNs208.aux_sym_71, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurable_of_measure_lem_2 (D : AuxNs208 sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.aux_sym_257 k δ t| * aux_sym_1195 T F t :=
  (continuous_abs.measurable.comp (measurable_lem_65 D k δ)).mul (continuous_of_measure_lem_2 hF).measurable

theorem integral_ennreal_ne_lem (D : AuxNs208 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.integralNormEnnrealDef T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrable_of_measure_lem_5 (D : AuxNs208 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.integralNormEnnrealDef T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.aux_sym_257 k δ t| * aux_sym_1195 T F t :=
  ⟨(measurable_of_measure_lem_2 D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _))).2
      (lt_top_iff_ne_top.2 (integral_ennreal_ne_lem D h k))⟩

theorem integral_sum_eq_of_measure_lem (D : AuxNs208 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.integralNormEnnrealDef T δ F ≠ ⊤) :
    (D.integralNormEnnrealDef T δ F).toReal = ∑ k, ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => integral_ennreal_ne_lem D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _))
    (measurable_of_measure_lem_2 D k δ hF).aestronglyMeasurable).symm

theorem integrable_of_measure_lem_3 (D : AuxNs208 sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.integralNormEnnrealDef T δ F ≠ ⊤) :
    Integrable fun t => D.aux_sym_257 k δ t * (D.aux_sym_71 T k F F t).re := by
  refine Integrable.mono' ((integrable_of_measure_lem_5 D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((measurable_lem_65 D k δ).mul
      (Complex.measurable_re.comp (continuous_lem_76 D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := norm_sum_le_lem_5 D T k F F t
    rw [Real.mul_self_sqrt (aux_le_lem_10644 _ _ _)] at h1
    calc |D.aux_sym_257 k δ t| * |(D.aux_sym_71 T k F F t).re|
        ≤ |D.aux_sym_257 k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * aux_sym_1195 T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) := by ring

theorem integrable_of_measure_lem_4 (D : AuxNs208 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_step_27221 : D.integralNormEnnrealDef T δ F ≠ ⊤) (h_step_18094 : D.integralNormEnnrealDef T δ P ≠ ⊤) :
    Integrable fun t => |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t)) := by
  refine Integrable.mono' ((integrable_of_measure_lem_5 D hF h_step_27221 k).add (integrable_of_measure_lem_5 D hP h_step_18094 k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (measurable_lem_65 D k δ)).mul
      ((continuous_of_measure_lem_2 hF).sqrt.mul (continuous_of_measure_lem_2 hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))‖ ≤
      |D.aux_sym_257 k δ t| * aux_sym_1195 T F t + |D.aux_sym_257 k δ t| * aux_sym_1195 T P t
    have a := Real.sqrt_nonneg (aux_sym_1195 T F t)
    have b := Real.sqrt_nonneg (aux_sym_1195 T P t)
    have ha := Real.mul_self_sqrt (aux_le_lem_10644 T F t)
    have hb := Real.mul_self_sqrt (aux_le_lem_10644 T P t)
    have hw := abs_nonneg (D.aux_sym_257 k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(aux_sym_1195 T F t) * √(aux_sym_1195 T P t) ≤ aux_sym_1195 T F t + aux_sym_1195 T P t := by
      nlinarith [sq_nonneg (√(aux_sym_1195 T F t) - √(aux_sym_1195 T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem norm_sum_le_of_measure_lem (D : AuxNs208 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.aux_sym_257 k δ t * (D.aux_sym_71 T k (F + P) (F + P) t).re -
        D.aux_sym_257 k δ t * (D.aux_sym_71 T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))) +
        |D.aux_sym_257 k δ t| * aux_sym_1195 T P t) := by
  rw [← mul_sub, ← Complex.sub_re, of_measure_lem D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := norm_sum_le_lem_5 D T k F P t
  have h2 := norm_sum_le_lem_5 D T k P F t
  have h3 := norm_sum_le_lem_5 D T k P P t
  have h_step_40482 : √(aux_sym_1195 T P t) * √(aux_sym_1195 T P t) = aux_sym_1195 T P t :=
    Real.mul_self_sqrt (aux_le_lem_10644 _ _ _)
  have aux_sym_8919 : |(D.aux_sym_71 T k F P t + D.aux_sym_71 T k P F t + D.aux_sym_71 T k P P t).re| ≤
      ‖D.aux_sym_71 T k F P t‖ + ‖D.aux_sym_71 T k P F t‖ + ‖D.aux_sym_71 T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.aux_sym_257 k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(aux_sym_1195 T P t) * √(aux_sym_1195 T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(aux_sym_1195 T P t) * √(aux_sym_1195 T P t))) :=
        mul_le_mul_of_nonneg_left (aux_sym_8919.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [h_step_40482]; ring

theorem integral_le_of_measure_lem (D : AuxNs208 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_step_27221 : D.integralNormEnnrealDef T δ F ≠ ⊤) (h_step_18094 : D.integralNormEnnrealDef T δ P ≠ ⊤) :
    ∫ t, |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t)) ≤
      √(∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T F t) * √(∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T P t) := by
  have h_step_46425 : ∀ t, 0 ≤ |D.aux_sym_257 k δ t| * aux_sym_1195 T F t :=
    fun t => mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _)
  have aux_sym_8061 : ∀ t, 0 ≤ |D.aux_sym_257 k δ t| * aux_sym_1195 T P t :=
    fun t => mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _)
  have hfg : ∀ t, |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t)) =
      √(|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) * √(|D.aux_sym_257 k δ t| * aux_sym_1195 T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))
        = (√|D.aux_sym_257 k δ t| * √|D.aux_sym_257 k δ t|) * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.aux_sym_257 k δ t| * aux_sym_1195 T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_of_measure_lem_2 D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrable_of_measure_lem_5 D hF h_step_27221 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (h_step_46425 t)).symm)
  have aux_sym_8069 : MemLp (fun t => √(|D.aux_sym_257 k δ t| * aux_sym_1195 T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_of_measure_lem_2 D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrable_of_measure_lem_5 D hP h_step_18094 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (aux_sym_8061 t)).symm)
  have e1 : ∫ t, √(|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) ^ (2 : ℝ) =
      ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (h_step_46425 t)])
  have e2 : ∫ t, √(|D.aux_sym_257 k δ t| * aux_sym_1195 T P t) ^ (2 : ℝ) =
      ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (aux_sym_8061 t)])
  calc ∫ t, |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))
      = ∫ t, √(|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) * √(|D.aux_sym_257 k δ t| * aux_sym_1195 T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.aux_sym_257 k δ t| * aux_sym_1195 T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.aux_sym_257 k δ t| * aux_sym_1195 T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF aux_sym_8069
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end MeasurableMeasureNs102

open MeasurableMeasureNs102 in
theorem AuxNs208.le_of_measure_lem_5 (D : AuxNs208 sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.integralNormEnnrealDef T δ (P + Q) ≤ 2 * D.integralNormEnnrealDef T δ P + 2 * D.integralNormEnnrealDef T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurable_of_measure_lem_2 D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurable_of_measure_lem_2 D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurable_of_measure_lem_2 D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.aux_sym_257 k δ t| * aux_sym_1195 T P t := mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _)
    have hz : 0 ≤ |D.aux_sym_257 k δ t| * aux_sym_1195 T Q t := mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (le_of_measure_lem_8 hP hQ t) (abs_nonneg (D.aux_sym_257 k δ t))
    calc ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.aux_sym_257 k δ t| * aux_sym_1195 T P t) +
            2 * (|D.aux_sym_257 k δ t| * aux_sym_1195 T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.integralNormEnnrealDef T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * aux_sym_1195 T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open MeasurableMeasureNs102 in
theorem AuxNs208.le_of_measure_lem_9 (D : AuxNs208 sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_step_27221 : D.integralNormEnnrealDef T δ F ≠ ⊤) (h_step_18094 : D.integralNormEnnrealDef T δ P ≠ ⊤) :
    |D.integralSumDef_2 T δ (F + P) - D.integralSumDef_2 T δ F| ≤
      D.normSumDef_2 * (2 * √((D.integralNormEnnrealDef T δ F).toReal * (D.integralNormEnnrealDef T δ P).toReal) +
        (D.integralNormEnnrealDef T δ P).toReal) := by
  have h_step_10666 : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have h_step_11281 : D.integralNormEnnrealDef T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_step_27221,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_step_18094⟩) (D.le_of_measure_lem_5 hF hP)
  have diff : D.integralSumDef_2 T δ (F + P) - D.integralSumDef_2 T δ F =
      ∑ k, ∫ t, (D.aux_sym_257 k δ t * (D.aux_sym_71 T k (F + P) (F + P) t).re -
        D.aux_sym_257 k δ t * (D.aux_sym_71 T k F F t).re) := by
    unfold AuxNs208.integralSumDef_2
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrable_of_measure_lem_3 D k h_step_10666 h_step_11281) (integrable_of_measure_lem_3 D k hF h_step_27221)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (aux_le_lem_10644 _ _ _)
  have aux_sym_3896 : ∀ k, ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T F t ≤ (D.integralNormEnnrealDef T δ F).toReal := by
    intro k
    rw [integral_sum_eq_of_measure_lem D hF h_step_27221]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have h_step_40968 : ∀ k, ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T P t ≤ (D.integralNormEnnrealDef T δ P).toReal := by
    intro k
    rw [integral_sum_eq_of_measure_lem D hP h_step_18094]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, AuxNs208.normSumDef_2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrable_of_measure_lem_4 D k hF hP h_step_27221 h_step_18094
  have hw := integrable_of_measure_lem_5 D hP h_step_18094 k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))) +
        |D.aux_sym_257 k δ t| * aux_sym_1195 T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.aux_sym_257 k δ t * (D.aux_sym_71 T k (F + P) (F + P) t).re -
        D.aux_sym_257 k δ t * (D.aux_sym_71 T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))) +
            |D.aux_sym_257 k δ t| * aux_sym_1195 T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => norm_sum_le_of_measure_lem D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.aux_sym_257 k δ t| * (√(aux_sym_1195 T F t) * √(aux_sym_1195 T P t))) +
            ∫ t, |D.aux_sym_257 k δ t| * aux_sym_1195 T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.integralNormEnnrealDef T δ F).toReal * √(D.integralNormEnnrealDef T δ P).toReal) +
            (D.integralNormEnnrealDef T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (h_step_40968 k)) hA
        exact (integral_le_of_measure_lem D k hF hP h_step_27221 h_step_18094).trans (mul_le_mul (Real.sqrt_le_sqrt (aux_sym_3896 k))
          (Real.sqrt_le_sqrt (h_step_40968 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end aux_sym_10207
