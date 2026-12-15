import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.WittSubspace.DeductionIdeal106
import Proofs.ConvexMeasure.DeductionSubmoduleMem276

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private lemma schemes_curves_eq_lem_3818 : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

private lemma convex_measure_eq_of_measurable_lem_154 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (v : logSpace K) :
    MeasurePreserving (fun p : X × logSpace K => (p.1, p.2 + v)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)

private lemma integral_eq_of_measurable_sum_lem {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : AEMeasurable G (μ.prod volume)) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  have h_step_hyp_40434 : G =ᵐ[μ.prod volume] hG.mk G := hG.ae_eq_mk
  have h1 : ∀ ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K,
        hG.mk G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) := by
    intro ε
    apply lintegral_congr_ae
    exact ae_restrict_of_ae
      ((convex_measure_eq_of_measurable_lem_154 μ (logEmbedding K (Additive.ofMul ε))).quasiMeasurePreserving.ae_eq_comp h_step_hyp_40434)
  rw [tsum_congr h1, lintegral_congr_ae h_step_hyp_40434]
  exact integral_eq_of_measurable_sum_lem_2 μ (hG.mk G) hG.measurable_mk

private lemma convex_measure_mem_of_ideal_measurable_lem {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have hw0 : ((torsionOrder K : ℕ) : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  apply (ENNReal.mul_right_inj hw0 (ENNReal.natCast_ne_top _)).mp
  rw [witt_subspace_prop_of_ideal_sum_lem S
    (fun b => ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, G b p ∂(μ.prod volume)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  have ha : (a : K) ∈ S := a.2.1
  simp only [hinv _ _ ha]
  exact integral_eq_of_measurable_sum_lem μ (G a) (hG a)

theorem convex_measure_mem_of_ideal_measurable_lem_2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal) (hG : ∀ a, Measurable (G a))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, G a p ∂(μ.prod volume) := by
  exact convex_measure_mem_of_ideal_measurable_lem μ S G (fun a => (hG a).aemeasurable) hinv

private lemma sum_integral_eq_of_integrable_measurable_lem {ι Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (H : ι → Y → ℝ) (hH : ∀ i, Integrable (H i) ν)
    (hp : ∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν ≠ ⊤)
    (hn : ∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν ≠ ⊤) :
    ∑' i, ∫ y, H i y ∂ν =
      (∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν).toReal -
        (∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν).toReal := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hH _)]
  rw [Summable.tsum_sub (ENNReal.summable_toReal hp) (ENNReal.summable_toReal hn),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hp (ENNReal.le_tsum i)),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hn (ENNReal.le_tsum i))]

private lemma ideal_measurable_norm_le_lem (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self x)

private lemma convex_measure_prop_of_ideal_measurable_lem {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (H : K → X × logSpace K → ℝ)
    (hH : ∀ a, AEStronglyMeasurable (H a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      H ((ε : K) * a) p = H a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ p in Set.univ ×ˢ infPlaceDef_4 K, H b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, H a p ∂(μ.prod volume) := by
  have hnorm := convex_measure_mem_of_ideal_measurable_lem μ S (fun a p => ‖H a p‖ₑ) (fun a => (hH a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  have hpos := convex_measure_mem_of_ideal_measurable_lem μ S (fun a p => ENNReal.ofReal (H a p))
    (fun a => (hH a).aemeasurable.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  have hneg := convex_measure_mem_of_ideal_measurable_lem μ S (fun a p => ENNReal.ofReal (-H a p))
    (fun a => (hH a).aemeasurable.neg.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm hpos hneg
  have h_lt_hyp_808 := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p => ideal_measurable_norm_le_lem (H a p))
  have prop_fld_2238 := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
      (ideal_measurable_norm_le_lem (-H a p)).trans_eq (enorm_neg _))
  have h_eq_hyp_1948 := hfin
  rw [← hnorm] at h_eq_hyp_1948
  have h_step_hyp_24618 := h_lt_hyp_808
  rw [← hpos] at h_step_hyp_24618
  have hnB := prop_fld_2238
  rw [← hneg] at hnB
  rw [sum_integral_eq_of_integrable_measurable_lem ((μ.prod volume).restrict (Set.univ ×ˢ infPlaceDef_4 K))
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} => H b) (fun b => ⟨(hH b).restrict,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top h_eq_hyp_1948 (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
        ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, ‖H b p‖ₑ ∂(μ.prod volume)) b))⟩) h_step_hyp_24618 hnB,
    sum_integral_eq_of_integrable_measurable_lem (μ.prod volume) (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} => H a) (fun a => ⟨hH a,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
        x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
        ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume)) a))⟩) h_lt_hyp_808 prop_fld_2238,
    hpos, hneg]

theorem convex_measure_prop_of_ideal_measurable_lem_2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) ∧
    ∫ p in Set.univ ×ˢ infPlaceDef_4 K, (∑' b : {b : K // b ∈ S ∧ b ≠ 0}, G b p) ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫ p, G a p ∂(μ.prod volume) := by
  have : Countable K := schemes_curves_eq_lem_3818
  have hnorm := convex_measure_mem_of_ideal_measurable_lem μ S (fun a p => ‖G a p‖ₑ) (fun a => (hG a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm
  have hB := hfin
  rw [← hnorm] at hB
  have coeff_norm_le_fld_2 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      Integrable (G b) ((μ.prod volume).restrict (Set.univ ×ˢ infPlaceDef_4 K)) := fun b =>
    ⟨(hG b).restrict, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hB (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
      ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, ‖G b p‖ₑ ∂(μ.prod volume)) b))⟩
  have h_step_hyp_36426 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      Integrable (G a) (μ.prod volume) := fun a =>
    ⟨hG a, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
      x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
      ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume)) a))⟩
  have h_step_hyp_46550 : Summable (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun a => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G a)
  have h_sum_hyp_226 : Summable (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ∫ p in Set.univ ×ˢ infPlaceDef_4 K, G b p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hB) fun b => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G b)
  refine ⟨h_step_hyp_46550, ?_⟩
  rw [integral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) p => G b p) (fun b => (hG b).restrict) hB]
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).re = ∫ y, (f y).re ∂ν := fun ν f hf => (integral_re hf).symm
  have core_arithmetic_eq_of_has_deriv_lem : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).im = ∫ y, (f y).im ∂ν := fun ν f hf => (integral_im hf).symm
  apply Complex.ext
  · rw [Complex.re_tsum h_sum_hyp_226, Complex.re_tsum h_step_hyp_46550, tsum_congr fun b => core_arithmetic_eq_of_has_deriv_lem_2 _ _ (coeff_norm_le_fld_2 b),
      tsum_congr fun a => core_arithmetic_eq_of_has_deriv_lem_2 _ _ (h_step_hyp_36426 a)]
    exact convex_measure_prop_of_ideal_measurable_lem μ S (fun a p => (G a p).re)
      (fun a => Complex.continuous_re.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_re_le_norm _)))
  · rw [Complex.im_tsum h_sum_hyp_226, Complex.im_tsum h_step_hyp_46550, tsum_congr fun b => core_arithmetic_eq_of_has_deriv_lem _ _ (coeff_norm_le_fld_2 b),
      tsum_congr fun a => core_arithmetic_eq_of_has_deriv_lem _ _ (h_step_hyp_36426 a)]
    exact convex_measure_prop_of_ideal_measurable_lem μ S (fun a p => (G a p).im)
      (fun a => Complex.continuous_im.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_im_le_norm _)))

end ZetaLSeriesNs44

end Deduction
