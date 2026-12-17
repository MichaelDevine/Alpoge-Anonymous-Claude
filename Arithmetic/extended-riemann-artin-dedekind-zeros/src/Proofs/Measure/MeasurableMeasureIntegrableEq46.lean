import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureNumberFieldPlaceEq9
import Proofs.Measure.MeasurableMeasureIntegrable137
import Proofs.Measure.MeasurableMeasureIntegrableEq31
import Proofs.Measure.MeasurableMeasureIntegrable131
import Proofs.Measure.MeasureIntegralNumberField14

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux_sym_5713 (x : ℝ) : complexDef_348 x * complexDef_348 x = 1 := by
  unfold complexDef_348; split_ifs <;> norm_num

private theorem eq_of_place_finset_lem_7 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    aux_sym_2475 A x * aux_sym_2475 A x = 1 := by
  unfold aux_sym_2475
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ aux_sym_5713 _

private theorem aux_sym_4317 (x : ℝ) : complexDef_348 x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold complexDef_348
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem complex_eq_of_place_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    placeFinrankComplexDef K A (s.re : ℂ) = (((placeFinrankComplexDef K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [placeFinrankComplexDef]

private theorem complex_norm_of_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A y * aux_sym_8395 A a (fun v ↦ t * aux_sym_9940 y v))‖ : ℝ) : ℂ) =
      aux_sym_2475 A a * ((t : ℂ) ^ (placeFinrankComplexDef K A (s.re : ℂ) - 1) *
        (auxDef_3914 A y * aux_sym_8395 A a (fun v ↦ t * aux_sym_9940 y v))) := by
  have h1 : placeFinrankComplexDef K A (s.re : ℂ) - 1 = (((placeFinrankComplexDef K A s).re - 1 : ℝ) : ℂ) := by
    rw [complex_eq_of_place_finset_lem]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [auxDef_3914, aux_sym_8395, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : aux_sym_2475 A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold aux_sym_2475; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ aux_sym_4317 _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem measure_integral_of_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (measure_integrable_of_place_lem A s hs a ha).1
  have h_step_1634 := (measure_integrable_of_place_lem A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))‖ : ℝ) : ℂ) =
      aux_sym_2475 A a * ((p.1 : ℂ) ^ (placeFinrankComplexDef K A (s.re : ℂ) - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact complex_norm_of_place_lem A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, h_step_1634]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * eq_of_place_finset_lem_7 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (auxDef_3914 A p.2 * aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem continuous_of_place_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      auxDef_3914 A p.2 * aux_sym_8395 A b (fun v ↦ p.1 * aux_sym_9940 p.2 v)) := by
  have hl := aux_sym_8687 (K := K)
  unfold auxDef_3914 aux_sym_8395 aux_sym_9940
  fun_prop

private theorem aux_sym_8797 (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (auxDef_3914 A p.2 * aux_sym_8395 A b (fun v ↦ p.1 * aux_sym_9940 p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (continuous_of_place_finset_lem A b).measurable

private instance h_step_38292 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem aux_ne_zero_lem_482 (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem finrank_complex_of_place_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A) (placeFinrankComplexDef K A s) ∧
    mellin (fun t ↦ aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A) (placeFinrankComplexDef K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A s *
        complexNormSumDef_7 (S : Set K) (fun a ↦ w a * aux_sym_2475 A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
    (auxDef_3914 A p.2 * aux_sym_8395 A b (fun v ↦ p.1 * aux_sym_9940 p.2 v))) with h_step_15761
  have h_step_40784 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (aux_sym_8797 A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [h_step_15761]
    rw [of_place_finset_lem, ← hunit ε a ha]
    ring
  have aux_sym_8385 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [h_step_15761, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [measure_integral_of_place_lem A s hs0 a (aux_ne_zero_lem_482 _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [aux_sym_8385]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (norm_mem_lem S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := measure_integral_ne_zero_of_measurable_lem_2 (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (h_step_40784 b).aestronglyMeasurable) hinv hfin
  have hU' := measure_integral_ne_zero_of_measurable_lem_4 (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (h_step_40784 b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ aux_sym_1128 K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have h_step_19778 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have aux_sym_9572 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (h_step_40784 b).aestronglyMeasurable) h_step_19778
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K))) := fun b ↦
    ⟨(h_step_40784 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K)))) b)
      (lt_top_iff_ne_top.mpr h_step_19778)⟩
  have aux_sym_10464 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (h_step_40784 b).aestronglyMeasurable.integral_prod_right'
  have h_step_556 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (aux_sym_1128 K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (aux_sym_1128 K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (h_step_40784 b).enorm.aemeasurable
  have h_step_4050 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top h_step_19778 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [h_step_556]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have aux_sym_9278 := integral_tsum hgm h_step_4050
  have h_step_2528 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (aux_sym_1128 K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (h_step_40784 b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (aux_sym_1128 K)))
      fun b ↦ ((h_step_40784 b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← h_step_556]
    exact h_step_19778
  have aux_sym_2202 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (placeFinrankComplexDef K A s - 1) • (aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K)) := by
    filter_upwards [h_step_2528, ae_restrict_mem measurableSet_Ioi] with t aux_sym_799 aux_sym_4050
    have ht : (0 : ℝ) < t := aux_sym_4050
    have hc : (t : ℂ) ^ (placeFinrankComplexDef K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have aux_sym_4939 : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (placeFinrankComplexDef K A s - 1) *
        (w b * (auxDef_3914 A y * aux_sym_8395 A b (fun v ↦ t * aux_sym_9940 y v))) := fun b y ↦ by
      simp only [h_step_15761]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (aux_sym_1128 K)) =
        ‖(t : ℂ) ^ (placeFinrankComplexDef K A s - 1)‖ₑ * ∫⁻ y in aux_sym_1128 K,
          ‖w b * (auxDef_3914 A y * aux_sym_8395 A (b : K) (fun v ↦ t * aux_sym_9940 y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [aux_sym_4939, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in aux_sym_1128 K,
        ‖w b * (auxDef_3914 A y * aux_sym_8395 A (b : K) (fun v ↦ t * aux_sym_9940 y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at aux_sym_799
      exact lt_irrefl _ aux_sym_799
    rw [integral_sum_ne_zero_of_place_lem S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [aux_sym_4939]
    exact (integral_const_mul _ _).symm
  have h_step_33616 : mellin (fun t ↦ aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A) (placeFinrankComplexDef K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae aux_sym_2202
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (placeFinrankComplexDef K A s - 1) •
        (aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuous_of_place_complex_lem S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (placeFinrankComplexDef K A s - 1) • (aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (aux_sym_2202.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (aux_sym_1128 K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr h_step_4050
  · rw [h_step_33616, aux_sym_9278]
    simp only [← aux_sym_10464]
    rw [← aux_sym_9572, hU]
    have h_step_16401 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * placeComplexFinsetDef_6 A s *
            ((w a * aux_sym_2475 A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [h_step_15761]
      rw [integral_const_mul, (measure_integrable_of_place_lem A s hs0 a (aux_ne_zero_lem_482 _ a.2.2)).2]
      ring
    rw [tsum_congr h_step_16401, tsum_mul_left]
    rfl


end aux_sym_9369

end AuxNs288
