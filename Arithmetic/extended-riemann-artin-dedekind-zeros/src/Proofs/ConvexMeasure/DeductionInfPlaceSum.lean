import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.ConvexMeasure.DeductionLogEq130
import Proofs.ConvexMeasure.DeductionInfPlace44
import Proofs.WittSubspace.DeductionWittSubspaceEqPart4

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma inf_place_sum_exists_lem_2 (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma exp_eq_of_inf_place_lem_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
      (IsAbsLtPred12 A y * matrixDef_738 A a (fun v ↦ Real.exp τ * expInfPlaceDef y v))) =
      infPlaceDef_38 A s a (fun v ↦ τ + infPlaceSumInfPlaceDef y v) := by
  have coeff_ne_zero_of_val_lem : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero coeff_ne_zero_of_val_lem, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + infPlaceSumInfPlaceDef y v : ℝ) : ℂ) =
      infPlaceFinrankCardDef K A s * τ + ∑ w ∈ A, ((infPlaceSumInfPlaceDef y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, inf_place_sum_exists_lem_2]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (infPlaceSumInfPlaceDef y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * infPlaceSumInfPlaceDef y v : ℝ) = 0 :=
        inf_place_eq_zero_of_sum_lem y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (infPlaceSumInfPlaceDef y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (infPlaceSumInfPlaceDef y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (infPlaceSumInfPlaceDef y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold infPlaceFinrankCardDef
    ring
  unfold infPlaceDef_38 IsAbsLtPred12 matrixDef_738
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (infPlaceFinrankCardDef K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((expInfPlaceDef y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (infPlaceSumInfPlaceDef y x : ℂ)) := by
    intro x
    rw [expInfPlaceDef, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (infPlaceFinrankCardDef K A s - 1)) = cexp (infPlaceFinrankCardDef K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def measurableExpDef (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_exp_eq_lem_2 : Measurable measurableExpDef :=
  Real.measurable_exp.real_toNNReal

private lemma exp_eq_lem_120 :
    (volume.withDensity (fun τ ↦ (measurableExpDef τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have h_step_hyp_6472 : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [h_step_hyp_6472, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [measurableExpDef, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma measurable_log_exp_eq_lem : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma val_prod_mem_lem :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (measurableExpDef p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← exp_eq_lem_120, ← prod_withDensity_left (measurable_exp_eq_lem_2.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (measurableExpDef τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem convex_measure_prop_of_inf_place_integrable_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A s * infPlaceProdInfPlaceDef A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, zmodDef_48⟩ := integrable_abs_eq_of_inf_place_lem A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ measurableExpDef p.1) :=
    measurable_exp_eq_lem_2.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    measurable_log_exp_eq_lem.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, measurableExpDef p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (infPlaceFinrankCardDef K A s - 1) * (IsAbsLtPred12 A p.2 * matrixDef_738 A a
        (fun v ↦ Real.exp p.1 * expInfPlaceDef p.2 v))) =
      infPlaceDef_38 A s a (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, measurableExpDef, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact exp_eq_of_inf_place_lem_2 A s a p.1 p.2
  rw [val_prod_mem_lem]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrable_iff_of_inf_place_lem _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, measurableExpDef p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (infPlaceFinrankCardDef K A s - 1) * (IsAbsLtPred12 A q.2 * matrixDef_738 A a
          (fun v ↦ q.1 * expInfPlaceDef q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, infPlaceDef_38 A s a (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, finrank_integral_eq_of_inf_place_lem, zmodDef_48]
    push_cast
    rw [inv_pow]
    field_simp

end ZetaLSeriesNs44

end Deduction
