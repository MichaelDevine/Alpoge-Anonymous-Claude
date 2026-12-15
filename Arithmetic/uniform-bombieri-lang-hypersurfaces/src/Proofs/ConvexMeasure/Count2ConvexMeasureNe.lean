import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)


namespace ConvexMeasureNs790

variable {X : Type} {n : ℕ}

theorem convex_measure_ne_zero_lem_140 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_le_lem_576 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem mvpoly_poly_exists_lem_254 [TopologicalSpace X] (U : MatrixLinearNs626 X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.ComplexAnalyticNs154 f) :
    U.ComplexAnalyticNs154 g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem schemes_curves_prop_of_matrix_lem_10 [TopologicalSpace X] (U : MatrixLinearNs626 X n) {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem convex_measure_eq_lem_2010 [TopologicalSpace X] (U : MatrixLinearNs626 X n) (c : ℂ) : U.ComplexAnalyticNs154 fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def submoduleDef_322 [TopologicalSpace X] (U : MatrixLinearNs626 X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.ComplexAnalyticNs154 f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem core_arithmetic_eq_lem_23912 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.mass_2 g = U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem fin_place_log_sum_exists_lem_2 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass_2 g ≤ U.mass_2 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem matrix_linear_eq_lem_2422 (U : MatrixLinearNs626 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.mass_2 (fun x => c * g x) = c * U.mass_2 g := by
  unfold MatrixLinearNs626.mass_2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem convex_measure_eq_lem_4566 [TopologicalSpace X] (U : MatrixLinearNs626 X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.submoduleDef_2 w = U.submoduleDef_2 w' := by
  ext f
  simp only [MatrixLinearNs626.submoduleDef_2, Set.mem_ofPred_eq]
  rw [core_arithmetic_eq_lem_23912 U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem norm_eq_lem_108 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem matrix_linear_eq_lem_1530 {ι : Type} [Fintype ι] (V : MatrixLinearNs626 X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < cont_measurable_norm_eq_lem W x) (hB : B x = Real.log (cont_measurable_norm_eq_lem W x)) :
    V.convexMeasureDef_24 W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + matrixNormSumDef (V.p x) := by linarith [convex_measure_ne_zero_lem_140 (V.p x)]
  simp only [MatrixLinearNs626.convexMeasureDef_24, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MatrixLinearNs626.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem convex_measure_mem_of_norm_lem (U : MatrixLinearNs626 X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.ComplexAnalyticNs154 h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + matrixNormSumDef (U.p x)) (hg : g ∈ U.matrix_linear_eventually_lem_2 φ) :
    h * g ∈ U.matrix_linear_eventually_lem_2 (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨schemes_curves_prop_of_matrix_lem_10 U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (fin_place_log_sum_exists_lem_2 U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + matrixNormSumDef (U.p x) := by linarith [convex_measure_ne_zero_lem_140 (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [norm_eq_lem_108, norm_eq_lem_108]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + matrixNormSumDef (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), MatrixLinearNs626.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + matrixNormSumDef (U.p x)))
      = (‖h x‖ ^ 2 / (1 + matrixNormSumDef (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem convex_measure_eq_lem_6268 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (i : Fin n) :
    U.ComplexAnalyticNs154 fun x => U.p x i := by
  have := ((l.matrix_linear_prop_of_norm_lem_16 n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem convex_measure_prop_lem_120 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (hB : U.MatrixLinearNs220 B)
    (c : ℝ) :
    U.ConvexMeasureAlgebraNs (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.1))

theorem cont_prop_lem_12 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) :
    ContinuousOn φ U.Ω :=
  ((l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem cont_exp_norm_eq_lem (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.deriv_sum_eq_of_analytic_lem n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem submodule_eq_lem_222 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) :
    (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) : Set (X → ℂ)) = U.matrix_linear_eventually_lem_2 φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (cont_prop_lem_12 l U hU hφ).neg))

theorem submodule_iff_lem_186 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) ↔ f ∈ U.matrix_linear_eventually_lem_2 φ := by
  rw [← SetLike.mem_coe, submodule_eq_lem_222 l U hU hφ]

theorem sum_eq_of_cont_measurable_lem (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.mass_2 (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.mass_2 fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem convex_measure_mem_lem_462 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ)
    {g : X → ℂ} (hg : U.ComplexAnalyticNs154 g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.matrix_linear_eventually_lem_2 (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.matrix_linear_eventually_lem_2 (φ + U.α)) : g ∈ U.matrix_linear_eventually_lem_2 φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := cont_prop_lem_12 l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact cont_exp_norm_eq_lem l U hU hg hα
    | some j => exact cont_exp_norm_eq_lem l U hU (schemes_curves_prop_of_matrix_lem_10 U (convex_measure_eq_lem_6268 l U hU j) hg) hα
  have heq : U.mass_2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.mass_2 (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + matrixNormSumDef (U.p x) := by linarith [convex_measure_ne_zero_lem_140 (U.p x)]
    rw [norm_eq_lem_108, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + matrixNormSumDef (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), MatrixLinearNs626.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = matrixNormSumDef (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, sum_eq_of_cont_measurable_lem l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.mass_2 (funext fun x => (norm_eq_lem_108 _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.mass_2 (funext fun x => (norm_eq_lem_108 _ _).symm)) (hp j).2.2

theorem convex_measure_mem_of_exp_norm_lem (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (a : Space2 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (h_sum_hyp_258 : (U.slice a).mass_2 (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.slice a).α) := by
  have h_step_hyp_18126 := (l.slice n X U hU).2 a ha
  refine ⟨mvpoly_poly_exists_lem_254 _ (fun x hx => (Set.indicator_of_mem hx F).symm) (h_step_hyp_18126.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := h_step_hyp_18126.2.2.2.2.2.1
  refine lt_of_le_of_lt (fin_place_log_sum_exists_lem_2 _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, norm_eq_lem_108]
    have coreArithmeticDef_1016 : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + matrixNormSumDef ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), norm_eq_lem_108]
    rw [← coreArithmeticDef_1016]
    apply ENNReal.ofReal_le_ofReal
    have h_eq_hyp_6460 := hC x hx
    have ht : 0 < 1 + matrixNormSumDef ((U.slice a).p x) := by linarith [convex_measure_ne_zero_lem_140 ((U.slice a).p x)]
    have coreArithmeticDef_1410 : 1 + matrixNormSumDef ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [coreArithmeticDef_1410]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have matrix_linear_eq_lem_5150 : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6460 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at matrix_linear_eq_lem_5150
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (by positivity)
      _ = _ := by ring
  · rw [matrix_linear_eq_lem_2422 _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_sum_hyp_258

theorem convex_measure_exists_of_log_lem_4 (ext : ArtinGaloisDefsNs) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (a : Space2 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (h_step_hyp_59764 : ∀ i, U.MatrixLinearNs1264 (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < cont_measurable_norm_eq_lem W x ∧ B x = Real.log (cont_measurable_norm_eq_lem W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).submoduleDef_2 ((U.slice a).convexMeasureDef_24 W 1 m) := by
    rw [convex_measure_eq_lem_4566 (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => matrix_linear_eq_lem_1530 _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, h_zmod_eq_hyp_14, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (h_step_hyp_59764 i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [convex_measure_eq_lem_4566 U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => matrix_linear_eq_lem_1530 _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, h_zmod_eq_hyp_14 hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem mvpoly_poly_eq_lem_728 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem mvpoly_poly_ne_zero_lem_252 (l : CoreArithmeticNs134) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : Space2 k, MvPolynomial.eval a Q ≠ 0 := by
  let T : MatrixLinearNs626 (Space2 k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (Space2 k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (Space2 k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.IsMvpolyPolyAbsNeZeroPred2 := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have h_step_hyp_59684 : T.ComplexAnalyticNs154 fun a => MvPolynomial.eval a Q := ((l.matrix_linear_prop_of_norm_lem_16 k _ T hT).1 Q).1
  have coeff_ne_zero_of_val_lem : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.deriv_sum_eq_of_analytic_lem k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ h_step_hyp_59684 coeff_ne_zero_of_val_lem).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : Space2 (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def mvpolyPolyDef_450 {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem mvpoly_poly_eq_lem_1298 {k : ℕ} (a : Space2 (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (mvpolyPolyDef_450 v) = wt a v := by
  cases v with
  | none => simp [mvpolyPolyDef_450, wt]
  | some j => by_cases hj : j = 0 <;> simp [mvpolyPolyDef_450, wt, hj]

theorem mvpoly_poly_eq_lem_1832 {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : Space2 (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval mvpolyPolyDef_450 P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [mvpoly_poly_eq_lem_1298]

theorem mvpoly_poly_ne_zero_lem_272 {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval mvpolyPolyDef_450 P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← mvpoly_poly_eq_lem_1832, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : Space2 (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have core_arithmetic_eq_lem_15176 : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [core_arithmetic_eq_lem_15176, mvpoly_poly_eq_lem_728 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def IsMatrixLinearExistsPred280 (U : MatrixLinearNs626 X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem convex_measure_prop_lem_790 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (i : Option (Fin (n + 1))) :
    U.ComplexAnalyticNs154 (IsMatrixLinearExistsPred280 U i) := by
  cases i with
  | none => exact convex_measure_eq_lem_2010 U 1
  | some j => exact convex_measure_eq_lem_6268 l U hU j

omit [TopologicalSpace X] in
theorem norm_le_lem_124 (U : MatrixLinearNs626 X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖IsMatrixLinearExistsPred280 U i x‖ ^ 2 ≤ 1 + matrixNormSumDef (U.p x) := by
  cases i with
  | none => simp [IsMatrixLinearExistsPred280, convex_measure_ne_zero_lem_140 (U.p x)]
  | some j => simp only [IsMatrixLinearExistsPred280, Option.elim_some]; linarith [norm_le_lem_576 (U.p x) j]

omit [TopologicalSpace X] in
theorem sum_exists_lem_40 (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1)) :
    (∑ i, wt a i • IsMatrixLinearExistsPred280 U i) = U.sum_eq_lem_32 a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, IsMatrixLinearExistsPred280, wt, MatrixLinearNs626.sum_eq_lem_32,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem convex_measure_eq_zero_lem_614 (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.sum_eq_lem_32 a x = 0 :=
  sub_eq_zero.2 hx.2

end ConvexMeasureNs790

theorem ConvexMeasureNs790 : IsMatrixLinearEqPred998 := by
  intro l ext sat div matrix_linear_le_lem_2338 mvpoly_poly_ne_zero_lem_320 n X _ U B m hU hB hm
  have hBf : U.MatrixLinearNs220 B := hB
  obtain ⟨r, W, h_step_hyp_59764, hW⟩ := hB
  have t1 := ConvexMeasureNs790.convex_measure_prop_lem_120 l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := ConvexMeasureNs790.convex_measure_prop_lem_120 l U hU hBf (m : ℝ)
  have h_finite_hyp_38 := (l.val_fld_2340 (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (h_finite_hyp_38 _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α))) := (h_finite_hyp_38 _ t0).1
  obtain ⟨χ, hχ, h_step_hyp_37404⟩ := mvpoly_poly_ne_zero_lem_320 n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have core_arithmetic_exists_lem_630 : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have idealDef_134 : ∀ k : ℕ, U.ConvexMeasureAlgebraNs (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    ConvexMeasureNs790.convex_measure_prop_lem_120 l U hU hBf _
  obtain ⟨P, e, hP0, h_step_hyp_40060, h_eq_hyp_998⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (ConvexMeasureNs790.IsMatrixLinearExistsPred280 U)
    (ConvexMeasureNs790.submoduleDef_322 U) (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 χ))
    (fun k => Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨ConvexMeasureNs790.schemes_curves_prop_of_matrix_lem_10 U (ConvexMeasureNs790.convex_measure_prop_lem_790 l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (ConvexMeasureNs790.submodule_iff_lem_186 l U hU (idealDef_134 k) g).1 hg
      refine (ConvexMeasureNs790.submodule_iff_lem_186 l U hU (idealDef_134 (k + 1)) _).2 ?_
      rw [core_arithmetic_exists_lem_630 k]
      exact ConvexMeasureNs790.convex_measure_mem_of_norm_lem U (ConvexMeasureNs790.convex_measure_prop_lem_790 l U hU i)
        (fun x _ => ConvexMeasureNs790.norm_le_lem_124 U i x) hg')
    (fun k g hg hi => by
      refine (ConvexMeasureNs790.submodule_iff_lem_186 l U hU (idealDef_134 k) g).2 ?_
      have hi' : ∀ i,
          ConvexMeasureNs790.IsMatrixLinearExistsPred280 U i * g ∈ U.matrix_linear_eventually_lem_2 ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← core_arithmetic_exists_lem_630 k]
          exact (ConvexMeasureNs790.submodule_iff_lem_186 l U hU (idealDef_134 (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [ConvexMeasureNs790.IsMatrixLinearExistsPred280, Option.elim_none, one_mul] at h1
      exact ConvexMeasureNs790.convex_measure_mem_lem_462 l U hU (idealDef_134 k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (h_finite_hyp_38 χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have h_step_hyp_34204 : ∀ j, (b j : X → ℂ) ∈ U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (ConvexMeasureNs790.submodule_iff_lem_186 l U hU t1 _).1 (b j).2
  have h_step_hyp_21918 : ∀ᵐ a : Space2 (n + 1), ∀ j,
      (U.slice a).mass_2 (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => matrix_linear_le_lem_2338 n X U _ hU ?_ (h_step_hyp_34204 j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (ConvexMeasureNs790.cont_exp_norm_eq_lem l U hU
      (h_step_hyp_34204 j).1 (ConvexMeasureNs790.cont_prop_lem_12 l U hU t1))).congr
      fun x _ => ConvexMeasureNs790.norm_eq_lem_108 _ _
  have h_step_hyp_34942 : ∀ᵐ a : Space2 (n + 1), MvPolynomial.eval (ConvexMeasureNs790.wt a) P ≠ 0 := by
    filter_upwards [ConvexMeasureNs790.mvpoly_poly_ne_zero_lem_252 l (n + 1) _ (ConvexMeasureNs790.mvpoly_poly_ne_zero_lem_272 h_step_hyp_40060 hP0)]
      with a ha
    rwa [ConvexMeasureNs790.mvpoly_poly_eq_lem_1832] at ha
  filter_upwards [(l.slice n X U hU).1, h_step_hyp_21918, h_step_hyp_34942] with a ha h_sum_hyp_258 hPa
  have h_step_hyp_18126 := (l.slice n X U hU).2 a ha
  have coeffSumDef_6 := ConvexMeasureNs790.convex_measure_prop_lem_120 l (U.slice a) h_step_hyp_18126.1 (h_step_hyp_18126.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((ConvexMeasureNs790.submodule_iff_lem_186 l _ h_step_hyp_18126.1 coeffSumDef_6 _).2 ?_)
      exact ConvexMeasureNs790.convex_measure_mem_of_exp_norm_lem l U hU a ha m (h_step_hyp_34204 j) (h_sum_hyp_258 j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := ConvexMeasureNs790.convex_measure_exists_of_log_lem_4 ext U hU a ha W h_step_hyp_59764 hW m hm
        ((ConvexMeasureNs790.submodule_iff_lem_186 l _ h_step_hyp_18126.1 coeffSumDef_6 f).1 hf)
      exact ⟨⟨F, (ConvexMeasureNs790.submodule_iff_lem_186 l U hU t1 F).2 hF⟩, hFf⟩
  have matrix_linear_le_lem_662 : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.sum_eq_lem_32 a)
  have h_step_hyp_54352 : ∀ g : Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (ConvexMeasureNs790.submodule_iff_lem_186 l U hU t0 g).1 g.2
    show U.sum_eq_lem_32 a * (g : X → ℂ) ∈ _
    rw [← ConvexMeasureNs790.sum_exists_lem_40 U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((ConvexMeasureNs790.submodule_iff_lem_186 l U hU t1 _).2 ?_)
    rw [matrix_linear_le_lem_662]
    exact ConvexMeasureNs790.convex_measure_mem_of_norm_lem U (ConvexMeasureNs790.convex_measure_prop_lem_790 l U hU i)
      (fun x _ => ConvexMeasureNs790.norm_le_lem_124 U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α))) h_step_hyp_54352
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.sum_eq_lem_32 a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (ConvexMeasureNs790.submodule_iff_lem_186 l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have det_exists_lem_30 : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.sum_eq_lem_32 a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, ConvexMeasureNs790.convex_measure_eq_zero_lem_614 U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have h_eq_hyp_1120 := (ConvexMeasureNs790.submodule_iff_lem_186 l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, constantH⟩ := (div n X U a F hU h_eq_hyp_1120.1).2.1 hF0
      have hg' : U.ComplexAnalyticNs154 (U.Ω.indicator g) :=
        ConvexMeasureNs790.mvpoly_poly_exists_lem_254 U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have h_norm_lt_hyp_86 : U.sum_eq_lem_32 a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (constantH x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (h_eq_hyp_1120.2.1 x hx).symm
      have h_mem_hyp_224 : U.Ω.indicator g ∈ U.core_arithmetic_eq_lem_244 χ :=
        h_step_hyp_37404 a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [h_norm_lt_hyp_86]; exact h_eq_hyp_1120)
      have hg0 := h_eq_hyp_998 (ConvexMeasureNs790.wt a) hPa _ (Submodule.subset_span h_mem_hyp_224)
        (by rw [ConvexMeasureNs790.sum_exists_lem_40, h_norm_lt_hyp_86]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact h_norm_lt_hyp_86
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← det_exists_lem_30, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end Arithmetic2.MilnorWood.Count2
