import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.WittSubspace.DeductionInfPlaceExp
import Proofs.WittSubspace.DeductionWittSubspaceEqPart4
import Proofs.WittSubspace.DeductionWittSubspaceInf

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma measurable_prop_lem_58 (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (infPlaceDef_4 K) := by
  unfold infPlaceDef_4
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma convex_measure_lt_lem_168 (K : Type*) [Field K] [NumberField K] :
    volume (infPlaceDef_4 K) < ⊤ := by
  unfold infPlaceDef_4
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma convex_measure_prop_of_inf_place_cont_lem (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ IsAbsLtPred12 A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((inf_place_sum_eq_of_cont_lem v.1).div_const 2))

private lemma convex_measure_prop_of_inf_place_cont_lem_4 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ matrixDef_738 A a (fun v ↦ p.1 * expInfPlaceDef p.2 v) := by
  simp only [matrixDef_738, expInfPlaceDef]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((inf_place_sum_eq_of_cont_lem v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma exp_card_le_of_inf_place_abs_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |infPlaceSumInfPlaceDef y v| ≤ R) :
    ‖IsAbsLtPred12 A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [IsAbsLtPred12, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma norm_le_of_inf_place_lem_14 (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * matrixDef_738 A a Y‖ ≤ B * ‖matrixDef_738 A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (norm_le_of_inf_place_lem_12 A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma norm_prop_of_inf_place_ideal_lem_2 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * matrixDef_738 A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ norm_le_of_inf_place_lem_14 A w B hw a δ Y hY)
    ((exp_eq_of_matrix_lem_8 S hS A _ fun _ ↦ hδ).mul_left B)

private lemma norm_prop_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖matrixLinearDef_20 (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖matrixDef_738 A (a : K) (fun _ ↦ δ)‖ := by
  rw [witt_subspace_prop_of_inf_place_sum_lem, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (norm_prop_of_inf_place_ideal_lem_2 S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ norm_le_of_inf_place_lem_14 A w B hw a δ Y hY)
      (norm_prop_of_inf_place_ideal_lem_2 S hS w B hw A δ hδ Y hY)
      ((exp_eq_of_matrix_lem_8 S hS A _ fun _ ↦ hδ).mul_left B))

private lemma cont_abs_le_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        IsAbsLtPred12 A p.2 * matrixLinearDef_20 (S : Set K) w A (fun v ↦ p.1 * expInfPlaceDef p.2 v))
      {p | ∀ v, δ ≤ p.1 * expInfPlaceDef p.2 v} := by
  refine ((convex_measure_prop_of_inf_place_cont_lem A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [witt_subspace_prop_of_inf_place_sum_lem]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖matrixDef_738 A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (convex_measure_prop_of_inf_place_cont_lem_4 A (a : K))).continuousOn)
    ((exp_eq_of_matrix_lem_8 S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact norm_le_of_inf_place_lem_14 A w B hw a δ _ hp

private lemma inf_place_eq_lem_10 (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    IsAbsLtPred12 (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * matrixDef_738 ∅ 0 Y) = w 0 := by
  simp [IsAbsLtPred12, matrixDef_738]

private lemma convex_measure_eq_zero_of_inf_place_lem (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    IsAbsLtPred12 A y * (w 0 * matrixDef_738 A 0 Y) = 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by simp)
  simp [matrixDef_738, h0, hA]

omit [NumberField K] in
private lemma convex_measure_ne_zero_of_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma convex_measure_ne_zero_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * matrixDef_738 A (a : K) Y) :
    matrixLinearDef_20 (S : Set K) w A Y - w 0 * matrixDef_738 A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * matrixDef_738 A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [witt_subspace_prop_of_inf_place_sum_lem, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * matrixDef_738 A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem cont_prop_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (infPlaceDef_20 (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := abs_le_lem_338 (K := K)
  have hF := measurable_prop_lem_58 K
  have : IsFiniteMeasure (volume.restrict (infPlaceDef_4 K)) :=
    isFiniteMeasure_restrict.mpr (convex_measure_lt_lem_168 K).ne
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ y ∈ infPlaceDef_4 K, ∀ v, Real.exp (-R) ≤ expInfPlaceDef y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have h_le_hyp_8510 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in infPlaceDef_4 K,
    IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ infPlaceDef_4 K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInfPlaceDef p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (polynomial_rings_le_of_mvpoly_poly_lem_152 y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := cont_abs_le_of_inf_place_ideal_lem S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖matrixDef_738 A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v)) (infPlaceDef_4 K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (infPlaceDef_4 K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInfPlaceDef p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (exp_card_le_of_inf_place_abs_lem A R y (hR y hy))
      (norm_prop_of_inf_place_ideal_lem S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInfPlaceDef p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem exp_norm_le_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := abs_le_lem_338 (K := K)
  have hF := measurable_prop_lem_58 K
  have hvol := convex_measure_lt_lem_168 K
  have : IsFiniteMeasure (volume.restrict (infPlaceDef_4 K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ y ∈ infPlaceDef_4 K, ∀ v, Real.exp (-R) ≤ expInfPlaceDef y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := exp_norm_ne_zero_of_inf_place_ideal_lem S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, IsAbsLtPred12 A y * (w 0 * matrixDef_738 A 0 Y) = k) ∧
      polynomialRingsDef_56 K w A = ∫ _ in infPlaceDef_4 K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ inf_place_eq_lem_10 w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [polynomialRingsDef_56, mul_comm]
    · refine ⟨0, fun y Y ↦ convex_measure_eq_zero_of_inf_place_lem w A hA y Y, ?_⟩
      simp [polynomialRingsDef_56, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (infPlaceDef_4 K), c, hc, fun t ht ↦ ?_⟩
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ infPlaceDef_4 K, ∀ v, Real.exp (-R) ≤ t * expInfPlaceDef y v := fun y hy v ↦ by
    have := polynomial_rings_le_of_mvpoly_poly_lem_152 y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v))
      (volume.restrict (infPlaceDef_4 K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖matrixDef_738 A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := cont_abs_le_of_inf_place_ideal_lem S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (infPlaceDef_4 K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * expInfPlaceDef p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (exp_card_le_of_inf_place_abs_lem A R y (hR y hy))
        (norm_prop_of_inf_place_ideal_lem S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have matrix_linear_exists_lem_288 : ∀ y ∈ infPlaceDef_4 K,
      ‖IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * expInfPlaceDef y v with h_step_hyp_54166
    have h_lt_hyp_2004 : ∀ v, 0 < Y v := fun v ↦ mul_pos matrix_linear_exists_lem_1318 (Real.exp_pos _)
    have hsN := norm_prop_of_inf_place_ideal_lem_2 S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, convex_measure_ne_zero_of_inf_place_ideal_lem S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (exp_card_le_of_inf_place_abs_lem A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := convex_measure_ne_zero_of_ideal_lem S (fun a ↦ ‖w a * matrixDef_738 A a Y‖) hsN
    have det_eq_lem_132 := convex_measure_ne_zero_of_ideal_lem S (fun a ↦ ‖matrixDef_738 A a Y‖)
      (exp_eq_of_matrix_lem_8 S hS A Y h_lt_hyp_2004)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖matrixDef_738 A (a : K) Y‖) (fun a ↦ ?_) hs1 (det_eq_lem_132.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (expInfPlaceDef y) (polynomial_rings_le_of_mvpoly_poly_lem_152 y hy) t ht) hB
  have heq : infPlaceDef_20 (S : Set K) w A t - polynomialRingsDef_56 K w A = ∫ y in infPlaceDef_4 K,
      (IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (infPlaceDef_4 K) := norm_setIntegral_le_of_norm_le_const hvol matrix_linear_exists_lem_288
    _ = _ := by ring

end ZetaLSeriesNs44

end Deduction
