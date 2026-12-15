module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1322IntegralEq96Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def card_prod_le_lem_40 (x y : FilteredRingGrading L) : ℝ := ∫ p, p.1 * p.2 ∂complex_analytic_eq_lem_698 x y

private theorem integrable_eq_lem_210 (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable one_le_two

private theorem integrable_abs_integral_eq_lem (x y : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).integrable_mul (convex_measure_eq_lem_464 x y)

theorem integral_mem_lem (z x : FilteredRingGrading L) {U : Set ℝ} (hU : IsUpperSet U) :
    card_prod_le_lem_40 z (propIndicator (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂complex_analytic_eq_lem_698 z x := by
  have h := convex_measure_eq_lem_5052 id (U.indicator 1) convex_measure_eq_lem_3378 (convex_measure_prop_lem_1618 hU) z x
  rw [convex_measure_eq_lem_92] at h
  rw [convex_measure_mem_lem_60 x hU, card_prod_le_lem_40, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((convex_measure_prop_lem_1618 hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem integral_le_lem_20 (z x : FilteredRingGrading L) (a : ℝ) :
    card_prod_le_lem_40 z (propIndicator (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂complex_analytic_eq_lem_698 z x := by
  rw [← convex_measure_mem_lem_166, integral_mem_lem z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem integral_eq_lem_118 (z x : FilteredRingGrading L) : card_prod_le_lem_40 z (propIndicator ⊤) = ∫ p, p.1 ∂complex_analytic_eq_lem_698 z x := by
  simpa [x.top] using integral_mem_lem z x isUpperSet_univ

theorem integral_le_lem_148 (z x : FilteredRingGrading L) : card_prod_le_lem_40 z x = integralDef_30 (fun S => card_prod_le_lem_40 z (propIndicator S)) x := by
  simp only [integralDef_30, integral_le_lem_20]
  rw [integral_eq_lem_118 z x, integral_le_of_integrable_lem_8 (integrable_le_lem_10 measurable_snd measurable_fst
      (integrable_eq_lem_210 z x) (integrable_abs_integral_eq_lem z x)),
    integral_le_of_integrable_measurable_lem_2 measurable_snd measurable_fst (integrable_eq_lem_210 z x) (integrable_abs_integral_eq_lem z x)]
  rfl

theorem integrable_integral_le_lem_8 (z : FilteredRingGrading L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      card_prod_le_lem_40 z (propIndicator S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have artinGaloisDef_1108 : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (complex_analytic_eq_lem_698 z (propIndicator S)) := (integrable_const 1).indicator hs
  have h_integrable_hyp_128 : Integrable (fun p => g p * p.1) (complex_analytic_eq_lem_698 z (propIndicator S)) :=
    ((integrable_eq_lem_210 z (propIndicator S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (propIndicator S).step 1 = S := convex_measure_lt_lem_182 S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂complex_analytic_eq_lem_698 z (propIndicator S)) -
      if a ≤ 0 then ∫ p, g p ∂complex_analytic_eq_lem_698 z (propIndicator S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, tendsto_eq_lem_66, measurable_eq_lem_130, hS]
  refine ⟨(integrable_le_lem_10 measurable_fst artinGaloisDef_1108 gi h_integrable_hyp_128).congr (ae_of_all _ key), ?_⟩
  have h := integral_le_lem_20 z (propIndicator S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_le_of_integrable_measurable_lem_2 measurable_fst artinGaloisDef_1108 gi h_integrable_hyp_128]
  simp [g, indicator_apply, mul_comm]

theorem convex_measure_eq_zero_lem_1004 (z : FilteredRingGrading L) : card_prod_le_lem_40 z (propIndicator ⊥) = 0 := by
  simp [(integrable_integral_le_lem_8 z ⊥).2, CoreArithmeticExtendNs4.val_bot]

theorem convex_measure_le_lem_2770 (z : FilteredRingGrading L) (S T : L) :
    card_prod_le_lem_40 z (propIndicator S) + card_prod_le_lem_40 z (propIndicator T) ≤ card_prod_le_lem_40 z (propIndicator (S ⊔ T)) + card_prod_le_lem_40 z (propIndicator (S ⊓ T)) := by
  obtain ⟨core_arithmetic_le_lem_4728, h1⟩ := integrable_integral_le_lem_8 z S
  obtain ⟨core_arithmetic_le_lem_2850, h2⟩ := integrable_integral_le_lem_8 z T
  obtain ⟨core_arithmetic_le_lem_3670, h3⟩ := integrable_integral_le_lem_8 z (S ⊔ T)
  obtain ⟨core_arithmetic_le_lem_3792, h4⟩ := integrable_integral_le_lem_8 z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_add core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792]
  refine integral_mono (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850) (core_arithmetic_le_lem_3670.add core_arithmetic_le_lem_3792) fun a => ?_
  have linear_recurrence_eq_lem_486 := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 (z.step a) S T
  have linear_recurrence_eq_lem_500 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T
  dsimp only
  split_ifs <;> linarith

theorem convex_measure_le_lem_1318 (z : FilteredRingGrading L) {x y : FilteredRingGrading L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    card_prod_le_lem_40 z x + card_prod_le_lem_40 z y ≤ card_prod_le_lem_40 z (core_arithmetic_prop_lem_8 x y) := by
  rw [integral_le_lem_148 z x, integral_le_lem_148 z y, integral_le_lem_148 z (core_arithmetic_prop_lem_8 x y)]
  exact convex_measure_le_lem_2508 _ ⊤ (convex_measure_eq_zero_lem_1004 z) (fun a _ b _ => convex_measure_le_lem_2770 z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
