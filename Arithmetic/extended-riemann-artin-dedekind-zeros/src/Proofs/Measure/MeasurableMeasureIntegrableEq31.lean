import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureIntegrableIntegralEq67
import Proofs.Measure.MeasurableMeasureIntegrable97
import Proofs.Measure.MeasureNumberFieldPlaceEq5

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma place_complex_eq_of_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal})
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

private lemma complex_exp_of_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
      (auxDef_3914 A y * aux_sym_8395 A a (fun v ↦ Real.exp τ * aux_sym_9940 y v))) =
      placeComplexExpDef A s a (fun v ↦ τ + aux_sym_10876 y v) := by
  have aux_sym_8036 : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero aux_sym_8036, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + aux_sym_10876 y v : ℝ) : ℂ) =
      placeFinrankComplexDef K A s * τ + ∑ w ∈ A, ((aux_sym_10876 y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, place_complex_eq_of_finset_lem]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (aux_sym_10876 y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * aux_sym_10876 y v : ℝ) = 0 :=
        place_sum_eq_zero_lem y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (aux_sym_10876 y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (aux_sym_10876 y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (aux_sym_10876 y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold placeFinrankComplexDef
    ring
  unfold placeComplexExpDef auxDef_3914 aux_sym_8395
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (placeFinrankComplexDef K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((aux_sym_9940 y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (aux_sym_10876 y x : ℂ)) := by
    intro x
    rw [aux_sym_9940, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (placeFinrankComplexDef K A s - 1)) = cexp (placeFinrankComplexDef K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def aux_sym_5646 (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_lem_15 : Measurable aux_sym_5646 :=
  Real.measurable_exp.real_toNNReal

private lemma measure_exp_lem_3 :
    (volume.withDensity (fun τ ↦ (aux_sym_5646 τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have h_step_5657 : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [h_step_5657, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [aux_sym_5646, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma exp_lem_6 : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma prod_lem_109 :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (aux_sym_5646 p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← measure_exp_lem_3, ← prod_withDensity_left (measurable_lem_15.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (aux_sym_5646 τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem measure_integrable_of_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A s * aux_sym_2475 A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, aux_sym_1515⟩ := integrable_integral_eq_of_place_lem A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ aux_sym_5646 p.1) :=
    measurable_lem_15.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    exp_lem_6.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, aux_sym_5646 p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (placeFinrankComplexDef K A s - 1) * (auxDef_3914 A p.2 * aux_sym_8395 A a
        (fun v ↦ Real.exp p.1 * aux_sym_9940 p.2 v))) =
      placeComplexExpDef A s a (fun v ↦ p.1 + aux_sym_10876 p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, aux_sym_5646, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact complex_exp_of_place_lem A s a p.1 p.2
  rw [prod_lem_109]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrable_iff_of_place_complex_lem _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, aux_sym_5646 p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (placeFinrankComplexDef K A s - 1) * (auxDef_3914 A q.2 * aux_sym_8395 A a
          (fun v ↦ q.1 * aux_sym_9940 q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, placeComplexExpDef A s a (fun v ↦ p.1 + aux_sym_10876 p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, integral_finrank_of_place_lem, aux_sym_1515]
    push_cast
    rw [inv_pow]
    field_simp

end aux_sym_9369

end AuxNs288
