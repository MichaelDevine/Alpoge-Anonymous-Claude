module

public import Proofs.Measure.MeasureIntegralFilter7
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs857

def aux_sym_2265 (ε aux_sym_5807 : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * aux_sym_5807) aux_sym_5807 ∧ ev (μ / aux_sym_5807) = e ∧ 0 < aux_sym_235 (μ / aux_sym_5807)}

private theorem measurable_lem_166 (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem measurable_lem_112 : Measurable aux_sym_235 := by
  have h : aux_sym_235 = fun x => max 0 (x - ∑ v, |aux_decl_274 v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_lem_166 v).mul measurable_id))))).div_const 2

private theorem aux_lt_lem_35 {x : ℝ} (h : 0 < aux_sym_235 x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |aux_decl_274 v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : aux_sym_235 x = 0 := by
    unfold aux_sym_235
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem measurable_lem_146 (ε aux_sym_5807 : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (aux_sym_2265 ε aux_sym_5807 e) := by
  have aux_sym_398 : {μ : ℝ | ev (μ / aux_sym_5807) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / aux_sym_5807) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / aux_sym_5807) = e} := by
    rw [aux_sym_398]
    exact MeasurableSet.iInter fun v =>
      ((measurable_lem_166 v).comp (measurable_id.div_const aux_sym_5807)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < aux_sym_235 (μ / aux_sym_5807)} :=
    measurableSet_lt measurable_const (measurable_lem_112.comp (measurable_id.div_const aux_sym_5807))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem aux_lem_29367 {ε aux_sym_5807 : ℝ} (hε : 0 < ε) (h_step_21305 : 0 < aux_sym_5807) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (aux_sym_2265 ε aux_sym_5807 e)) ∧
      ∑ e ∈ E, ∫ μ in aux_sym_2265 ε aux_sym_5807 e, aux_sym_235 (μ / aux_sym_5807) / μ = ∫ x in Set.Ioc ε 1, aux_sym_235 x / x := by
  classical
  set g : ℝ → ℝ := fun μ => aux_sym_235 (μ / aux_sym_5807) / μ with hg
  have hgm : Measurable g := (measurable_lem_112.comp (measurable_id.div_const aux_sym_5807)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * aux_sym_5807) aux_sym_5807) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * aux_sym_5807)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_step_21305) hμ.1
    have hD0 : 0 ≤ aux_sym_235 (μ / aux_sym_5807) := aux_le_lem_5895 _
    have hD1 : aux_sym_235 (μ / aux_sym_5807) ≤ μ / aux_sym_5807 / 2 := aux_le_lem_384 (div_pos hμ0 h_step_21305).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc aux_sym_235 (μ / aux_sym_5807) ≤ μ / aux_sym_5807 / 2 := hD1
      _ = 1 / (2 * aux_sym_5807) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (aux_le_lem_2437 hε).1.toFinset
  refine ⟨E, measurable_lem_146 ε aux_sym_5807, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (aux_sym_2265 ε aux_sym_5807)) := by
    intro e _ e' _ aux_sym_8036
    refine Set.disjoint_left.2 fun μ h h' => aux_sym_8036 ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, aux_sym_2265 ε aux_sym_5807 e) ⊆ Set.Ioc (ε * aux_sym_5807) aux_sym_5807 := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have aux_sym_6647 : ∀ μ ∈ Set.Ioc (ε * aux_sym_5807) aux_sym_5807 \ ⋃ e ∈ E, aux_sym_2265 ε aux_sym_5807 e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_step_21305) hμ.1.1
    have hx : μ / aux_sym_5807 ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ h_step_21305).2 hμ.1.1, (div_le_one h_step_21305).2 hμ.1.2⟩
    have hD : aux_sym_235 (μ / aux_sym_5807) = 0 := by
      by_contra aux_sym_8036
      have hpos : 0 < aux_sym_235 (μ / aux_sym_5807) := lt_of_le_of_ne (aux_le_lem_5895 _) (Ne.symm aux_sym_8036)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / aux_sym_5807), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / aux_sym_5807, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in aux_sym_2265 ε aux_sym_5807 e, g μ = ∫ μ in Set.Ioc (ε * aux_sym_5807) aux_sym_5807, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => measurable_lem_146 ε aux_sym_5807 e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub aux_sym_6647]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * aux_sym_5807 ≤ aux_sym_5807)]
    have h_step_55675 : (fun x => aux_sym_235 x / x) = fun x => aux_sym_5807 * g (aux_sym_5807 * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ h_step_21305.ne', ← mul_div_assoc, mul_div_mul_left _ _ h_step_21305.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g h_step_21305.ne'
    rw [h_step_55675, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h_step_21305.ne', one_mul, mul_one, mul_comm aux_sym_5807 ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * aux_sym_5807) aux_sym_5807 = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem aux_subset_lem_51 {ε aux_sym_5807 : ℝ} (h_step_21305 : 0 < aux_sym_5807) : aux_sym_2265 ε aux_sym_5807 (fun _ => 1) ⊆ Set.Ioc (aux_sym_5807 / 2) aux_sym_5807 := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / aux_sym_5807 := aux_lt_lem_35 hD
  have h2 : ev (μ / aux_sym_5807) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / aux_sym_5807)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / aux_sym_5807)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / aux_sym_5807)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / aux_sym_5807) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have h_step_37854 : A 0 = 2 / 5 := by simp [A]
  rw [h_step_37854, div_lt_one hx] at hlt
  have h_step_6520 := (aux_lt_lem_265 hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ h_step_21305] at h_step_6520
  linarith

theorem aux_subset_lem_9 {ε aux_sym_5807 : ℝ} (h_step_21305 : 0 < aux_sym_5807) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    aux_sym_2265 ε aux_sym_5807 e ⊆ Set.Ioc (ε * aux_sym_5807) (2 / 5 * aux_sym_5807) := by
  intro μ hμ
  obtain ⟨hI, aux_sym_398, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / aux_sym_5807 := by rw [lt_div_iff₀ h_step_21305]; linarith
  apply he
  rw [← aux_sym_398]
  funext v
  exact aux_eq_lem_15930 hx v

end aux_sym_10207.Filter.AuxNs857
