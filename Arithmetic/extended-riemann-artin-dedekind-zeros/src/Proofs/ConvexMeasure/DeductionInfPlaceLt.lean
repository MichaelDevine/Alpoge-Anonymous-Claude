import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.ZetaLSeries.DeductionZetaLseriesMem
import Proofs.ConvexMeasure.DeductionSchemesCurvesEq
import Proofs.ConvexMeasure.DeductionInfPlaceSum
import Proofs.ConvexMeasure.DeductionMeasurable58
import Proofs.ConvexMeasure.DeductionSumNeZero

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem inf_place_lt_lem_8 (x : ℝ) : IsZetaLseriesLtPred x * IsZetaLseriesLtPred x = 1 := by
  unfold IsZetaLseriesLtPred; split_ifs <;> norm_num

private theorem convex_measure_eq_of_inf_place_lem_4 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    infPlaceProdInfPlaceDef A x * infPlaceProdInfPlaceDef A x = 1 := by
  unfold infPlaceProdInfPlaceDef
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ inf_place_lt_lem_8 _

private theorem inf_place_abs_eq_lem (x : ℝ) : IsZetaLseriesLtPred x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold IsZetaLseriesLtPred
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem convex_measure_eq_of_inf_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    infPlaceFinrankCardDef K A (s.re : ℂ) = (((infPlaceFinrankCardDef K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [infPlaceFinrankCardDef]

private theorem norm_eq_of_inf_place_lem_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A y * matrixDef_738 A a (fun v ↦ t * expInfPlaceDef y v))‖ : ℝ) : ℂ) =
      infPlaceProdInfPlaceDef A a * ((t : ℂ) ^ (infPlaceFinrankCardDef K A (s.re : ℂ) - 1) *
        (IsAbsLtPred12 A y * matrixDef_738 A a (fun v ↦ t * expInfPlaceDef y v))) := by
  have h1 : infPlaceFinrankCardDef K A (s.re : ℂ) - 1 = (((infPlaceFinrankCardDef K A s).re - 1 : ℝ) : ℂ) := by
    rw [convex_measure_eq_of_inf_place_lem]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [IsAbsLtPred12, matrixDef_738, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : infPlaceProdInfPlaceDef A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold infPlaceProdInfPlaceDef; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ inf_place_abs_eq_lem _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem finrank_norm_eq_of_inf_place_integral_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (convex_measure_prop_of_inf_place_integrable_lem A s hs a ha).1
  have h_eq_hyp_262 := (convex_measure_prop_of_inf_place_integrable_lem A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))‖ : ℝ) : ℂ) =
      infPlaceProdInfPlaceDef A a * ((p.1 : ℂ) ^ (infPlaceFinrankCardDef K A (s.re : ℂ) - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact norm_eq_of_inf_place_lem_2 A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, h_eq_hyp_262]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * convex_measure_eq_of_inf_place_lem_4 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (IsAbsLtPred12 A p.2 * matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem cont_prop_of_inf_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      IsAbsLtPred12 A p.2 * matrixDef_738 A b (fun v ↦ p.1 * expInfPlaceDef p.2 v)) := by
  have hl := inf_place_sum_eq_of_cont_lem (K := K)
  unfold IsAbsLtPred12 matrixDef_738 expInfPlaceDef
  fun_prop

private theorem measurable_le_lem_48 (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (IsAbsLtPred12 A p.2 * matrixDef_738 A b (fun v ↦ p.1 * expInfPlaceDef p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (cont_prop_of_inf_place_lem A b).measurable

private instance h_step_hyp_43358 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem convex_measure_ne_zero_lem_72 (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem finrank_eq_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A) (infPlaceFinrankCardDef K A s) ∧
    mellin (fun t ↦ infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A) (infPlaceFinrankCardDef K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A s *
        absSumDef_20 (S : Set K) (fun a ↦ w a * infPlaceProdInfPlaceDef A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
    (IsAbsLtPred12 A p.2 * matrixDef_738 A b (fun v ↦ p.1 * expInfPlaceDef p.2 v))) with h_step_hyp_17858
  have h_measurable_hyp_90 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (measurable_le_lem_48 A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [h_step_hyp_17858]
    rw [witt_subspace_eq_of_inf_place_lem_54, ← hunit ε a ha]
    ring
  have matrixLinearDef_1242 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [h_step_hyp_17858, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [finrank_norm_eq_of_inf_place_integral_lem A s hs0 a (convex_measure_ne_zero_lem_72 _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [matrixLinearDef_1242]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (abs_mem_of_ideal_lem S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := convex_measure_prop_of_ideal_measurable_lem_2 (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (h_measurable_hyp_90 b).aestronglyMeasurable) hinv hfin
  have hU' := convex_measure_mem_of_ideal_measurable_lem_2 (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (h_measurable_hyp_90 b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ infPlaceDef_4 K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have h_finite_hyp_64 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have val_fld_5822 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (h_measurable_hyp_90 b).aestronglyMeasurable) h_finite_hyp_64
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K))) := fun b ↦
    ⟨(h_measurable_hyp_90 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K)))) b)
      (lt_top_iff_ne_top.mpr h_finite_hyp_64)⟩
  have val_fld_6406 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (h_measurable_hyp_90 b).aestronglyMeasurable.integral_prod_right'
  have h_step_hyp_684 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (infPlaceDef_4 K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (infPlaceDef_4 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (h_measurable_hyp_90 b).enorm.aemeasurable
  have h_step_hyp_4618 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top h_finite_hyp_64 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [h_step_hyp_684]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have val_fld_5644 := integral_tsum hgm h_step_hyp_4618
  have h_step_hyp_2930 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (infPlaceDef_4 K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (h_measurable_hyp_90 b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (infPlaceDef_4 K)))
      fun b ↦ ((h_measurable_hyp_90 b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← h_step_hyp_684]
    exact h_finite_hyp_64
  have matrix_linear_exists_lem_288 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) • (infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K)) := by
    filter_upwards [h_step_hyp_2930, ae_restrict_mem measurableSet_Ioi] with t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
    have ht : (0 : ℝ) < t := polynomial_rings_eq_lem_2624
    have hc : (t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have val_fld_2938 : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) *
        (w b * (IsAbsLtPred12 A y * matrixDef_738 A b (fun v ↦ t * expInfPlaceDef y v))) := fun b y ↦ by
      simp only [h_step_hyp_17858]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (infPlaceDef_4 K)) =
        ‖(t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1)‖ₑ * ∫⁻ y in infPlaceDef_4 K,
          ‖w b * (IsAbsLtPred12 A y * matrixDef_738 A (b : K) (fun v ↦ t * expInfPlaceDef y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [val_fld_2938, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in infPlaceDef_4 K,
        ‖w b * (IsAbsLtPred12 A y * matrixDef_738 A (b : K) (fun v ↦ t * expInfPlaceDef y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at core_arithmetic_eq_lem_1284
      exact lt_irrefl _ core_arithmetic_eq_lem_1284
    rw [integral_ne_zero_of_inf_place_ideal_lem S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [val_fld_2938]
    exact (integral_const_mul _ _).symm
  have h_eq_hyp_5844 : mellin (fun t ↦ infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A) (infPlaceFinrankCardDef K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae matrix_linear_exists_lem_288
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) •
        (infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((cont_prop_of_inf_place_ideal_lem S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (infPlaceFinrankCardDef K A s - 1) • (infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (matrix_linear_exists_lem_288.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (infPlaceDef_4 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr h_step_hyp_4618
  · rw [h_eq_hyp_5844, val_fld_5644]
    simp only [← val_fld_6406]
    rw [← val_fld_5822, hU]
    have h_le_hyp_4510 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * cardInfPlaceDef_2 A s *
            ((w a * infPlaceProdInfPlaceDef A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [h_step_hyp_17858]
      rw [integral_const_mul, (convex_measure_prop_of_inf_place_integrable_lem A s hs0 a (convex_measure_ne_zero_lem_72 _ a.2.2)).2]
      ring
    rw [tsum_congr h_le_hyp_4510, tsum_mul_left]
    rfl


end ZetaLSeriesNs44

end Deduction
