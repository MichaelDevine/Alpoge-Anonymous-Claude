import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureNumberFieldPlaceEq4
import Proofs.Measure.MeasureNumberFieldPlaceEq5
import Proofs.Measure.MeasureNumberFieldPlaceEq7

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma measurable_of_number_field_lem (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (aux_sym_1128 K) := by
  unfold aux_sym_1128
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma measure_lt_of_number_field_lem (K : Type*) [Field K] [NumberField K] :
    volume (aux_sym_1128 K) < ⊤ := by
  unfold aux_sym_1128
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma continuous_of_place_finset_lem_2 (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ auxDef_3914 A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((aux_sym_8687 v.1).div_const 2))

private lemma aux_sym_10877 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ aux_sym_8395 A a (fun v ↦ p.1 * aux_sym_9940 p.2 v) := by
  simp only [aux_sym_8395, aux_sym_9940]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((aux_sym_8687 v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma norm_exp_le_of_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |aux_sym_10876 y v| ≤ R) :
    ‖auxDef_3914 A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [auxDef_3914, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma aux_sym_6242 (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * aux_sym_8395 A a Y‖ ≤ B * ‖aux_sym_8395 A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (norm_le_of_place_finset_lem A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma norm_of_place_complex_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * aux_sym_8395 A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ aux_sym_6242 A w B hw a δ Y hY)
    ((aux_lem_21798 S hS A _ fun _ ↦ hδ).mul_left B)

private lemma norm_sum_le_of_place_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖aux_sym_153 (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖aux_sym_8395 A (a : K) (fun _ ↦ δ)‖ := by
  rw [sum_eq_of_place_complex_lem, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (norm_of_place_complex_lem S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ aux_sym_6242 A w B hw a δ Y hY)
      (norm_of_place_complex_lem S hS w B hw A δ hδ Y hY)
      ((aux_lem_21798 S hS A _ fun _ ↦ hδ).mul_left B))

private lemma continuous_le_of_place_complex_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        auxDef_3914 A p.2 * aux_sym_153 (S : Set K) w A (fun v ↦ p.1 * aux_sym_9940 p.2 v))
      {p | ∀ v, δ ≤ p.1 * aux_sym_9940 p.2 v} := by
  refine ((continuous_of_place_finset_lem_2 A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [sum_eq_of_place_complex_lem]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖aux_sym_8395 A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (aux_sym_10877 A (a : K))).continuousOn)
    ((aux_lem_21798 S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact aux_sym_6242 A w B hw a δ _ hp

private lemma aux_sym_3107 (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    auxDef_3914 (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * aux_sym_8395 ∅ 0 Y) = w 0 := by
  simp [auxDef_3914, aux_sym_8395]

private lemma aux_sym_7566 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    auxDef_3914 A y * (w 0 * aux_sym_8395 A 0 Y) = 0 := by
  obtain ⟨v, aux_sym_6589⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero aux_sym_6589 (by simp)
  simp [aux_sym_8395, h0, hA]

omit [NumberField K] in
private lemma aux_ne_zero_lem_228 (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma sum_ne_zero_of_place_complex_lem (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * aux_sym_8395 A (a : K) Y) :
    aux_sym_153 (S : Set K) w A Y - w 0 * aux_sym_8395 A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * aux_sym_8395 A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [sum_eq_of_place_complex_lem, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * aux_sym_8395 A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem continuous_of_place_complex_lem (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (aux_sym_4454 (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := aux_le_lem_1477 (K := K)
  have hF := measurable_of_number_field_lem K
  have : IsFiniteMeasure (volume.restrict (aux_sym_1128 K)) :=
    isFiniteMeasure_restrict.mpr (measure_lt_of_number_field_lem K).ne
  have aux_sym_8976 : ∀ y ∈ aux_sym_1128 K, ∀ v, Real.exp (-R) ≤ aux_sym_9940 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have h_step_30439 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in aux_sym_1128 K,
    auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ aux_sym_1128 K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * aux_sym_9940 p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (aux_sym_8976 y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := continuous_le_of_place_complex_lem S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖aux_sym_8395 A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v)) (aux_sym_1128 K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (aux_sym_1128 K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * aux_sym_9940 p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (norm_exp_le_of_place_lem A R y (hR y hy))
      (norm_sum_le_of_place_lem S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * aux_sym_9940 p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem norm_exp_le_of_place_lem_3 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := aux_le_lem_1477 (K := K)
  have hF := measurable_of_number_field_lem K
  have hvol := measure_lt_of_number_field_lem K
  have : IsFiniteMeasure (volume.restrict (aux_sym_1128 K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have aux_sym_8976 : ∀ y ∈ aux_sym_1128 K, ∀ v, Real.exp (-R) ≤ aux_sym_9940 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := place_norm_ne_zero_of_finset_lem S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, auxDef_3914 A y * (w 0 * aux_sym_8395 A 0 Y) = k) ∧
      auxDef_348 K w A = ∫ _ in aux_sym_1128 K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ aux_sym_3107 w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [auxDef_348, mul_comm]
    · refine ⟨0, fun y Y ↦ aux_sym_7566 w A hA y Y, ?_⟩
      simp [auxDef_348, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (aux_sym_1128 K), c, hc, fun t ht ↦ ?_⟩
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ aux_sym_1128 K, ∀ v, Real.exp (-R) ≤ t * aux_sym_9940 y v := fun y hy v ↦ by
    have := aux_sym_8976 y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v))
      (volume.restrict (aux_sym_1128 K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖aux_sym_8395 A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := continuous_le_of_place_complex_lem S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (aux_sym_1128 K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * aux_sym_9940 p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (norm_exp_le_of_place_lem A R y (hR y hy))
        (norm_sum_le_of_place_lem S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have aux_sym_2202 : ∀ y ∈ aux_sym_1128 K,
      ‖auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * aux_sym_9940 y v with h_step_47949
    have h_step_48149 : ∀ v, 0 < Y v := fun v ↦ mul_pos aux_sym_9449 (Real.exp_pos _)
    have hsN := norm_of_place_complex_lem S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, sum_ne_zero_of_place_complex_lem S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (norm_exp_le_of_place_lem A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := aux_ne_zero_lem_228 S (fun a ↦ ‖w a * aux_sym_8395 A a Y‖) hsN
    have aux_sym_4074 := aux_ne_zero_lem_228 S (fun a ↦ ‖aux_sym_8395 A a Y‖)
      (aux_lem_21798 S hS A Y h_step_48149)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖aux_sym_8395 A (a : K) Y‖) (fun a ↦ ?_) hs1 (aux_sym_4074.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (aux_sym_9940 y) (aux_sym_8976 y hy) t ht) hB
  have heq : aux_sym_4454 (S : Set K) w A t - auxDef_348 K w A = ∫ y in aux_sym_1128 K,
      (auxDef_3914 A y * aux_sym_153 (S : Set K) w A (fun v ↦ t * aux_sym_9940 y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (aux_sym_1128 K) := norm_setIntegral_le_of_norm_le_const hvol aux_sym_2202
    _ = _ := by ring

end aux_sym_9369

end AuxNs288
