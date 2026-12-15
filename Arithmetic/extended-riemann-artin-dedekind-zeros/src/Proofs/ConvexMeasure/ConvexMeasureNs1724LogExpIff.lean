module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724

open AnalyticZeroFree

def IsLogExpIffPred {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (k₀ k₁ : ℤ) : CoreArithmeticNs2422 :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, val_fld_128⟩

theorem exp_iff_lem_10 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).absDef_114 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [CoreArithmeticNs2422.absDef_114, IsLogExpIffPred, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem convex_measure_ne_zero_of_cont_mono_lem (P : AbelianHeightsNs136) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (val_fld_128 : η ≤ 1 / 50) :
    ConvexMeasureNs1910 m (P.convex_measure_eq_lem_2594 h η) ∧ (∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1) ∧
      (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 h η) ∧
      ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).K),
        μ ∈ (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).absDef_114 i := by
  obtain ⟨hanti, hle, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  have hsup : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≠ 0 → ∃ i < (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).K,
      μ ∈ (IsLogExpIffPred hh hη val_fld_128 k₀ k₁).absDef_114 i := by
    intro j μ coeff_ne_zero_of_val_lem
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with hμ
    · obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := hsupp j _ coeff_ne_zero_of_val_lem
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [exp_iff_lem_10]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl coeff_ne_zero_of_val_lem
  have h_val_hyp_138 : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
    intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, h_val_hyp_138⟩, fun j μ => ?_, fun j hj => ?_⟩, h_val_hyp_138, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact witt_subspace_eq_zero_lem_174 _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [exp_iff_lem_10] at hμ hμ'
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hμ⟩ := hsup j μ coeff_ne_zero_of_val_lem
    exact hoff i hi hμ
  · intro j μ coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hμ⟩ := hsup j μ coeff_ne_zero_of_val_lem
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724
