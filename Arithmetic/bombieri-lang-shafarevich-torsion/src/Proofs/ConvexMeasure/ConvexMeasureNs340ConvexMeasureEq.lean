module

public import Proofs.ConvexMeasure.ConvexMeasureNs340MvpolyPolyIdeal
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart24

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : PolynomialRingsNs2058 E E}
  (h : CoreArithmeticNs2054 r) {ρ : CoreArithmeticNs1212 r} (W : ConvexMeasureNs1968 ρ)
include h

theorem convex_measure_eq_lem_5124 (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (artinGaloisDef_40 h W (y • e)).step b = (artinGaloisDef_40 h W e).step (b / y) := by
  rw [convex_measure_eq_lem_6170, convex_measure_eq_lem_6170, ← core_arithmetic_eq_lem_926 ρ e hy, mul_div_cancel₀ b hy.ne']

theorem convex_measure_eq_lem_432 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W (s • ξ)) (artinGaloisDef_40 h W (t • η)) =
      (FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η)).map fun p => (s * p.1, t * p.2) :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_5124 h W ξ hs,
      convex_measure_eq_lem_5124 h W η ht, ← FilteredRingGrading.tendsto_eq_lem_66]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem convex_measure_eq_lem_4066 (e : E) {y : ℝ} (hy : 0 < y) : (artinGaloisDef_40 h W (y • e)).schemes_curves_eq_lem_2 = (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.map (y * ·) :=
  FilteredRingGrading.convex_measure_eq_lem_4284 _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, convex_measure_eq_lem_5124 h W e hy, ← FilteredRingGrading.convex_measure_eq_lem_1800]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem convex_measure_eq_lem_5238 (e : E) : (artinGaloisDef_40 h W (-e)).schemes_curves_eq_lem_2 = (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.map fun x => -x := by
  have tail_neg : ∀ c, ((artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.map fun x => -x).real (Ici c) = (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.real (Iio b) = 1 - computable_eq_lem_18 ρ e b := fun b => by
    rw [FilteredRingGrading.integrable_integral_lt_lem_4, convex_measure_eq_lem_4832 h, convex_measure_eq_lem_6170, convex_measure_eq_lem_1970]
  refine convex_measure_eq_lem_1422 (fun c c' hc => ?_) fun c c' hc => ?_
  · have := convex_measure_le_lem_3226 h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [convex_measure_eq_lem_3256, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := convex_measure_le_lem_4312 h ρ e (-c)
    rw [neg_neg] at this
    rw [convex_measure_eq_lem_3256, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem exp_norm_integral_eq_lem_2 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := exp_norm_integral_eq_lem h W (t • e)
    rwa [convex_measure_eq_lem_4066 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [convex_measure_eq_lem_5238, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem integrable_exp_norm_eq_lem (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [exp_norm_integral_eq_lem_2]; exact ENNReal.ofReal_ne_top)

theorem exp_norm_integral_eq_lem_4 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    exp_norm_integral_eq_lem_2, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem norm_eq_zero_lem_10 (e : E) : (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (convex_measure_eq_of_integrable_measurable_lem measurable_id (by fun_prop) (integrable_exp_norm_eq_lem h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [exp_norm_integral_eq_lem_4, exp_integral_eq_lem_16]

theorem convex_measure_eq_zero_lem_974 (e : E) : (artinGaloisDef_40 h W e).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, norm_eq_zero_lem_10, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem convex_measure_eq_lem_5018 (ξ η : E) (a b : ℝ) : (artinGaloisDef_40 h W ξ).step a ⊓ (artinGaloisDef_40 h W η).step b =
    W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem ξ a ⟨0, 0⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0, 0⟩) :=
  (convex_measure_eq_lem_4902 W (convex_measure_le_lem_212 ρ _ _ _) (convex_measure_le_lem_1070 ρ _ _ _) (convex_measure_le_lem_212 ρ _ _ _) (convex_measure_le_lem_1070 ρ _ _ _)).symm

theorem convex_measure_eq_lem_744 (ξ η : E) :
    (artinGaloisDef_40 h W (ξ + η)).schemes_curves_eq_lem_2 = (FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η)).map fun p => p.1 + p.2 := by
  refine FilteredRingGrading.convex_measure_eq_lem_7298 (fun a b => ?_) (by simp [convex_measure_eq_zero_lem_974])
  rw [convex_measure_eq_lem_5018, convex_measure_eq_lem_6170]
  exact (W.read Unit).mono (h.core_arithmetic_le_lem_2008 ρ ξ η 0 a b)

theorem exp_norm_eq_lem_32 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    expIntegralDef_2 (FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := exp_norm_integral_eq_lem_4 h W (s • ξ + t • η) 1
  rw [convex_measure_eq_lem_744, convex_measure_eq_lem_432 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, expIntegralDef_2] using this

theorem convex_measure_eq_lem_2500 (ξ η : E) : ConvexMeasureNs1748 (FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η)) := by
  refine convex_measure_prop_of_integrable_exp_lem (fun s => ?_) fun t => ?_
  · have := integrable_exp_norm_eq_lem h W ξ s
    rw [← FilteredRingGrading.convex_measure_eq_lem_5260 _ (artinGaloisDef_40 h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := integrable_exp_norm_eq_lem h W η t
    rw [← FilteredRingGrading.convex_measure_eq_lem_2862 (artinGaloisDef_40 h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem convex_measure_eq_of_norm_lem_4 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η) = convexMeasureDef_62 p q s := by
  refine convex_measure_eq_lem_4250 (convex_measure_eq_lem_2500 h W ξ η) (exp_eq_lem_102 p q s) fun a ha b hb => ?_
  rw [exp_norm_eq_lem_32 h W ξ η ha hb, exp_eq_lem_130, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340
