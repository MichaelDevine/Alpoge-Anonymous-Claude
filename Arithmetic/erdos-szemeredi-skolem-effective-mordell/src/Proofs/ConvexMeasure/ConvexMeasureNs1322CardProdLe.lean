module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322ConvexMeasureMem
public import Proofs.ConvexMeasure.ConvexMeasureNs1322IntegralEq96
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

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
  have law := convex_measure_eq_lem_5052 _ _ convex_measure_eq_lem_3378 (convex_measure_prop_lem_1618 hU) z x
  rw [convex_measure_eq_lem_92] at law
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((convex_measure_prop_lem_1618 hU).mono.measurable.comp measurable_snd)
  rw [card_prod_le_lem_40, convex_measure_mem_lem_60 x hU, law, integral_map measurable_exp_eq_of_cont_lem_2.aemeasurable (by fun_prop)]
  rfl

theorem integral_le_lem_20 (z x : FilteredRingGrading L) (a : ℝ) :
    card_prod_le_lem_40 z (propIndicator (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂complex_analytic_eq_lem_698 z x := by
  rw [← convex_measure_mem_lem_166, integral_mem_lem z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem integral_eq_lem_118 (z x : FilteredRingGrading L) : card_prod_le_lem_40 z (propIndicator ⊤) = ∫ p, p.1 ∂complex_analytic_eq_lem_698 z x := by
  simpa [x.top] using integral_mem_lem z x isUpperSet_univ

theorem integral_le_lem_148 (z x : FilteredRingGrading L) : card_prod_le_lem_40 z x = integralDef_30 (fun S => card_prod_le_lem_40 z (propIndicator S)) x := by
  simp only [integralDef_30, integral_le_lem_20, integral_eq_lem_118 z x]
  rw [integral_le_of_integrable_lem_8 (integrable_le_lem_10 measurable_snd measurable_fst (integrable_eq_lem_210 z x) (integrable_abs_integral_eq_lem z x)),
    integral_le_of_integrable_measurable_lem_2 measurable_snd measurable_fst (integrable_eq_lem_210 z x) (integrable_abs_integral_eq_lem z x), card_prod_le_lem_40]

private theorem integral_le_lem_106 (z : FilteredRingGrading L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂complex_analytic_eq_lem_698 z (propIndicator S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂complex_analytic_eq_lem_698 z (propIndicator S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (propIndicator S).step 1 = S := convex_measure_lt_lem_182 S one_pos le_rfl
  congr 1
  · rw [← one, ← tendsto_eq_lem_66, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← measurable_eq_lem_130 z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem integrable_integral_le_lem_8 (z : FilteredRingGrading L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      card_prod_le_lem_40 z (propIndicator S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (complex_analytic_eq_lem_698 z (propIndicator S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have convex_measure_eq_lem_2568 : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (complex_analytic_eq_lem_698 z (propIndicator S)) :=
    ((integrable_eq_lem_210 z (propIndicator S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← integral_le_lem_106]
  refine ⟨integrable_le_lem_10 measurable_fst measurable_exp_eq_of_cont_lem_2 int convex_measure_eq_lem_2568, ?_⟩
  rw [integral_le_of_integrable_measurable_lem_2 measurable_fst measurable_exp_eq_of_cont_lem_2 int convex_measure_eq_lem_2568]
  simpa only [convex_measure_lt_lem_182 S one_pos le_rfl, mul_comm] using integral_le_lem_20 z (propIndicator S) 1

theorem convex_measure_eq_zero_lem_1004 (z : FilteredRingGrading L) : card_prod_le_lem_40 z (propIndicator ⊥) = 0 := by
  simp [(integrable_integral_le_lem_8 z ⊥).2, CoreArithmeticExtendNs4.val_bot]

theorem convex_measure_le_lem_2770 (z : FilteredRingGrading L) (S T : L) :
    card_prod_le_lem_40 z (propIndicator S) + card_prod_le_lem_40 z (propIndicator T) ≤ card_prod_le_lem_40 z (propIndicator (S ⊔ T)) + card_prod_le_lem_40 z (propIndicator (S ⊓ T)) := by
  simp only [(integrable_integral_le_lem_8 z _).2]
  rw [← integral_add (integrable_integral_le_lem_8 z _).1 (integrable_integral_le_lem_8 z _).1,
    ← integral_add (integrable_integral_le_lem_8 z _).1 (integrable_integral_le_lem_8 z _).1]
  refine integral_mono ((integrable_integral_le_lem_8 z _).1.add (integrable_integral_le_lem_8 z _).1)
    ((integrable_integral_le_lem_8 z _).1.add (integrable_integral_le_lem_8 z _).1) fun a => ?_
  have h₁ := ConvexMeasureNs2062.core_arithmetic_le_lem_6748 (z.step a) S T
  have h₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T
  dsimp only
  split_ifs <;> linarith

theorem convex_measure_le_lem_1318 (z : FilteredRingGrading L) {x y : FilteredRingGrading L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    card_prod_le_lem_40 z x + card_prod_le_lem_40 z y ≤ card_prod_le_lem_40 z (core_arithmetic_prop_lem_8 x y) := by
  rw [integral_le_lem_148 z x, integral_le_lem_148 z y, integral_le_lem_148 z (core_arithmetic_prop_lem_8 x y)]
  exact convex_measure_le_lem_2508 _ ⊤ (convex_measure_eq_zero_lem_1004 z) (fun S _ T _ => convex_measure_le_lem_2770 z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
