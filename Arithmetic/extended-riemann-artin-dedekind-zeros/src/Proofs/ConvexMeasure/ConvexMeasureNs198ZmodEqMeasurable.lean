module

public import Proofs.ConvexMeasure.FilterConvexMeasure226
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs198

def zmod_eq_of_measurable_lem_2 (ε core_arithmetic_eq_of_matrix_lem_476 : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476 ∧ ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e ∧ 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476)}

private theorem measurable_sum_mem_lem_6 (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem measurable_abs_sum_eq_lem : Measurable PolynomialRingsNs64 := by
  have h : PolynomialRingsNs64 = fun x => max 0 (x - ∑ v, |polynomial_rings_exists_lem_10 v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_sum_mem_lem_6 v).mul measurable_id))))).div_const 2

private theorem abs_sum_le_lem_6 {x : ℝ} (h : 0 < PolynomialRingsNs64 x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |polynomial_rings_exists_lem_10 v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : PolynomialRingsNs64 x = 0 := by
    unfold PolynomialRingsNs64
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem measurable_abs_eq_lem_8 (ε core_arithmetic_eq_of_matrix_lem_476 : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : {μ : ℝ | ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / core_arithmetic_eq_of_matrix_lem_476) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / core_arithmetic_eq_of_matrix_lem_476) = e} := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact MeasurableSet.iInter fun v =>
      ((measurable_sum_mem_lem_6 v).comp (measurable_id.div_const core_arithmetic_eq_of_matrix_lem_476)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476)} :=
    measurableSet_lt measurable_const (measurable_abs_sum_eq_lem.comp (measurable_id.div_const core_arithmetic_eq_of_matrix_lem_476))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem convex_measure_ne_zero_lem_190 {ε core_arithmetic_eq_of_matrix_lem_476 : ℝ} (hε : 0 < ε) (h_step_hyp_24042 : 0 < core_arithmetic_eq_of_matrix_lem_476) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e)) ∧
      ∑ e ∈ E, ∫ μ in zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ = ∫ x in Set.Ioc ε 1, PolynomialRingsNs64 x / x := by
  classical
  set g : ℝ → ℝ := fun μ => PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) / μ with hg
  have hgm : Measurable g := (measurable_abs_sum_eq_lem.comp (measurable_id.div_const core_arithmetic_eq_of_matrix_lem_476)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * core_arithmetic_eq_of_matrix_lem_476)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_step_hyp_24042) hμ.1
    have hD0 : 0 ≤ PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) := convex_measure_le_lem_2382 _
    have hD1 : PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) ≤ μ / core_arithmetic_eq_of_matrix_lem_476 / 2 := abs_sum_le_lem_10 (div_pos hμ0 h_step_hyp_24042).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) ≤ μ / core_arithmetic_eq_of_matrix_lem_476 / 2 := hD1
      _ = 1 / (2 * core_arithmetic_eq_of_matrix_lem_476) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (ncard_le_lem_26 hε).1.toFinset
  refine ⟨E, measurable_abs_eq_lem_8 ε core_arithmetic_eq_of_matrix_lem_476, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476)) := by
    intro e _ e' _ coeff_ne_zero_of_val_lem
    refine Set.disjoint_left.2 fun μ h h' => coeff_ne_zero_of_val_lem ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e) ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476 := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have witt_subspace_eq_zero_lem_174 : ∀ μ ∈ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476 \ ⋃ e ∈ E, zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_step_hyp_24042) hμ.1.1
    have hx : μ / core_arithmetic_eq_of_matrix_lem_476 ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ h_step_hyp_24042).2 hμ.1.1, (div_le_one h_step_hyp_24042).2 hμ.1.2⟩
    have hD : PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have hpos : 0 < PolynomialRingsNs64 (μ / core_arithmetic_eq_of_matrix_lem_476) := lt_of_le_of_ne (convex_measure_le_lem_2382 _) (Ne.symm coeff_ne_zero_of_val_lem)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / core_arithmetic_eq_of_matrix_lem_476), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / core_arithmetic_eq_of_matrix_lem_476, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e, g μ = ∫ μ in Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => measurable_abs_eq_lem_8 ε core_arithmetic_eq_of_matrix_lem_476 e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub witt_subspace_eq_zero_lem_174]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * core_arithmetic_eq_of_matrix_lem_476 ≤ core_arithmetic_eq_of_matrix_lem_476)]
    have h_eq_hyp_9734 : (fun x => PolynomialRingsNs64 x / x) = fun x => core_arithmetic_eq_of_matrix_lem_476 * g (core_arithmetic_eq_of_matrix_lem_476 * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ h_step_hyp_24042.ne', ← mul_div_assoc, mul_div_mul_left _ _ h_step_hyp_24042.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g h_step_hyp_24042.ne'
    rw [h_eq_hyp_9734, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h_step_hyp_24042.ne', one_mul, mul_one, mul_comm core_arithmetic_eq_of_matrix_lem_476 ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) core_arithmetic_eq_of_matrix_lem_476 = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem convex_measure_subset_lem_8 {ε core_arithmetic_eq_of_matrix_lem_476 : ℝ} (h_step_hyp_24042 : 0 < core_arithmetic_eq_of_matrix_lem_476) : zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 (fun _ => 1) ⊆ Set.Ioc (core_arithmetic_eq_of_matrix_lem_476 / 2) core_arithmetic_eq_of_matrix_lem_476 := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / core_arithmetic_eq_of_matrix_lem_476 := abs_sum_le_lem_6 hD
  have h2 : ev (μ / core_arithmetic_eq_of_matrix_lem_476) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / core_arithmetic_eq_of_matrix_lem_476)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / core_arithmetic_eq_of_matrix_lem_476)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / core_arithmetic_eq_of_matrix_lem_476)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / core_arithmetic_eq_of_matrix_lem_476) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have h_ne_zero_hyp_1368 : A 0 = 2 / 5 := by simp [A]
  rw [h_ne_zero_hyp_1368, div_lt_one hx] at hlt
  have h_le_hyp_1738 := (convex_measure_lt_lem_68 hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ h_step_hyp_24042] at h_le_hyp_1738
  linarith

theorem convex_measure_subset_lem_4 {ε core_arithmetic_eq_of_matrix_lem_476 : ℝ} (h_step_hyp_24042 : 0 < core_arithmetic_eq_of_matrix_lem_476) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    zmod_eq_of_measurable_lem_2 ε core_arithmetic_eq_of_matrix_lem_476 e ⊆ Set.Ioc (ε * core_arithmetic_eq_of_matrix_lem_476) (2 / 5 * core_arithmetic_eq_of_matrix_lem_476) := by
  intro μ hμ
  obtain ⟨hI, matrix_linear_eq_of_mvpoly_poly_lem_12, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / core_arithmetic_eq_of_matrix_lem_476 := by rw [lt_div_iff₀ h_step_hyp_24042]; linarith
  apply he
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  funext v
  exact abs_lt_lem_534 hx v

end ArtinDedekindLSeries.Filter.ConvexMeasureNs198
