module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

namespace ConvexMeasureNs1148

theorem log_exp_iff_lem_10 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔ h * Real.exp (k * η) < μ ∧ μ ≤ h * Real.exp ((k + 1) * η) := by
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]
  push_cast
  rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt h_step_hyp_31348,
    Real.log_le_iff_le_exp h_step_hyp_31348, lt_div_iff₀ hh, div_le_iff₀ hh, mul_comm (Real.exp _) h,
    mul_comm (Real.exp _) h]

theorem exp_sum_mem_lem_20 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (j : ℕ) :
    (fun μ => (P.convex_measure_eq_lem_2594 h η j μ : ℝ)) = fun μ => ∑ k ∈ Finset.Ico k₀ k₁,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ := by
  funext μ
  by_cases hμ : 0 < μ
  · simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, if_true]
    set k' := ⌈Real.log (μ / h) / η⌉ - 1 with hk'
    have hmem : ∀ k : ℤ, μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ k = k' := by
      intro k
      rw [Set.mem_Ioc, ← log_exp_iff_lem_10 hh hη hμ k, hk', eq_comm]
    rw [Finset.sum_eq_single k']
    · rw [Set.indicator_of_mem ((hmem k').2 rfl)]
    · intro k _ hk
      rw [Set.indicator_of_notMem fun h' => hk ((hmem k).1 h')]
    · intro hk
      rw [Set.indicator_of_mem ((hmem k').2 rfl)]
      by_contra coeff_ne_zero_of_val_lem
      have h0 : P j k' ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [h0]; rfl)
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k' h0
      exact hk (Finset.mem_Ico.2 ⟨ha, hb⟩)
  · simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, if_false, NNReal.coe_zero]
    refine (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem ?_ _).symm
    intro hmem
    have hpos : 0 < h * Real.exp (k * η) := mul_pos hh (Real.exp_pos _)
    exact hμ (hpos.trans hmem.1)

end ConvexMeasureNs1148

namespace AbelianHeightsNs136

def shift (P : AbelianHeightsNs136) (s : ℤ) : AbelianHeightsNs136 := fun j k => P j (k - s)

theorem measurable_lt_lem_22 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (h η : ℝ) :
    AnalyticZeroFree.ConvexMeasureNs1910 m (P.convex_measure_eq_lem_2594 h η) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (P j)).comp
      ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil).sub_const 1)
  · unfold convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.1 j _
    · exact zero_le_one
  · unfold convex_measure_eq_lem_2594
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.2.1 j _ hj
    · rfl

theorem convex_measure_le_lem_3280 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (g : AnalyticZeroFree.CoreArithmeticNs2422) (h0 : 0 ≤ k₀)
    (h1 : k₁ ≤ g.K) : g.CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 g.β g.η) := by
  have h_eq_hyp_7156 : ∀ (i : ℕ) (μ : ℝ), μ ∈ g.absDef_114 i →
      0 < μ ∧ ⌈Real.log (μ / g.β) / g.η⌉ - 1 = (i : ℤ) := by
    intro i μ hμ
    have hpos : 0 < μ := (mul_pos g.val_fld_5168 (Real.exp_pos _)).trans hμ.1
    refine ⟨hpos, (ConvexMeasureNs1148.log_exp_iff_lem_10 g.val_fld_5168 g.val_fld_6058 hpos i).2 ?_⟩
    push_cast
    exact hμ
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · obtain ⟨p, e⟩ := h_eq_hyp_7156 i μ hμ
    obtain ⟨p', e'⟩ := h_eq_hyp_7156 i μ' hμ'
    simp only [convex_measure_eq_lem_2594, p, p', if_true, e, e']
  · unfold convex_measure_eq_lem_2594
    split_ifs with hpos
    · by_contra coeff_ne_zero_of_val_lem
      set k := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k coeff_ne_zero_of_val_lem
      have core_arithmetic_exists_lem_758 : 0 ≤ k := h0.trans ha
      refine hμ k.toNat ?_ ?_
      · have : (k.toNat : ℤ) < g.K := by rw [Int.toNat_of_nonneg core_arithmetic_exists_lem_758]; exact hb.trans_le h1
        exact_mod_cast this
      · have hc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg core_arithmetic_exists_lem_758
        unfold AnalyticZeroFree.CoreArithmeticNs2422.absDef_114
        rw [hc]
        exact (ConvexMeasureNs1148.log_exp_iff_lem_10 g.val_fld_5168 g.val_fld_6058     hpos k).1 hk.symm
    · rfl

theorem exp_eq_lem_48 (P : AbelianHeightsNs136) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (s : ℤ) :
    P.convex_measure_eq_lem_2594 (h * Real.exp (s * η)) η = (P.shift s).convex_measure_eq_lem_2594 h η := by
  funext j μ
  unfold convex_measure_eq_lem_2594 shift
  split_ifs with hμ
  · congr 1
    have hl : Real.log (μ / (h * Real.exp (s * η))) / η = Real.log (μ / h) / η - s := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hμ hh).ne' (Real.exp_pos _).ne', Real.log_exp,
        sub_div, mul_div_assoc, div_self hη.ne', mul_one]
    rw [hl, Int.ceil_sub_intCast]
    ring
  · rfl

theorem sum_integral_mem_lem_22 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) : ∑ j ∈ Finset.range m, ∫ μ, (P.convex_measure_eq_lem_2594 h η j μ : ℝ) = h * P.wt η m k₀ k₁ := by
  have hj : ∀ j, ∫ μ, (P.convex_measure_eq_lem_2594 h η j μ : ℝ) = ∑ k ∈ Finset.Ico k₀ k₁,
      (P j k : ℝ) * (h * (Real.exp ((k + 1) * η) - Real.exp (k * η))) := by
    intro j
    rw [ConvexMeasureNs1148.exp_sum_mem_lem_20 hP hh hη j, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
      rw [integral_indicator_const _ measurableSet_Ioc, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hle), smul_eq_mul]
      ring
    · intro k _
      exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  simp only [hj, wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end AbelianHeightsNs136

end ArtinDedekindLSeries
