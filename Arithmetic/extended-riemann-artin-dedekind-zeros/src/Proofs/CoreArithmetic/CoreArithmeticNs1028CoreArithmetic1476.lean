module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs1028

open AnalyticZeroFree

def coreArithmeticDef_1476 (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) : CoreArithmeticNs2422 where
  β := β
  η := Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊
  K := ⌊T⌋₊
  val_fld_5168 := hβ
  val_fld_6058 := by
    have val_fld_2864 : 0 < T := by linarith
    have hfl : (0 : ℝ) < ⌊T⌋₊ := by
      have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    refine div_pos (Real.log_pos ?_) hfl
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ val_fld_2864]; linarith
    linarith
  prop_fld_1322 := by
    have val_fld_2864 : 0 < T := by linarith
    have hfl : (100 : ℝ) ≤ ⌊T⌋₊ := by
      have : (100 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have h4 : 0 ≤ 2 / T := by positivity
    have hx : 0 < 2 * (1 - 2 / T) := by
      have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ val_fld_2864]; linarith
      linarith
    have hl := Real.log_le_sub_one_of_pos hx
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem exp_eq_lem_136 (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) :
    Real.exp ((coreArithmeticDef_1476 β T hβ hT).K * (coreArithmeticDef_1476 β T hβ hT).η) = 2 * (1 - 2 / T) := by
  have val_fld_2864 : 0 < T := by linarith
  have hfl : (0 : ℝ) < ⌊T⌋₊ := by
    have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hx : 0 < 2 * (1 - 2 / T) := by
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ val_fld_2864]; linarith
    linarith
  show Real.exp ((⌊T⌋₊ : ℝ) * (Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊)) = _
  rw [mul_div_cancel₀ _ hfl.ne', Real.exp_log hx]

theorem exp_sum_mem_lem_16 (g : CoreArithmeticNs2422) (n : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range n, (g.absDef_114 j).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc g.β (g.β * Real.exp (n * g.η))).indicator (fun _ => (1 : ℝ≥0)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hη := g.val_fld_6058
    have hb : g.β ≤ g.β * Real.exp (n * g.η) :=
      le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (by positivity))
    have hc : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp (((n : ℝ) + 1) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le))
        g.val_fld_5168.le
    have hd : Disjoint (Set.Ioc g.β (g.β * Real.exp (n * g.η)))
        (Set.Ioc (g.β * Real.exp (n * g.η)) (g.β * Real.exp (((n : ℝ) + 1) * g.η))) :=
      Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    push_cast
    rw [← Set.Ioc_union_Ioc_eq_Ioc hb hc, Set.indicator_union_of_disjoint hd]
    rfl

theorem exp_sum_mem_lem_4 (g : CoreArithmeticNs2422) :
    (fun μ => ∑ j ∈ Finset.range g.K, (g.absDef_114 j).indicator (1 : ℝ → ℝ≥0) μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0) :=
  funext fun μ => exp_sum_mem_lem_16 g g.K μ

theorem core_arithmetic_eq_lem_19918 (n : ℕ) (a b : ℝ) :
    ConvexMeasureNs1910 n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
    · simp
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le _ | (exfalso; omega) | simp
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    rw [if_neg (by omega)]

theorem core_arithmetic_le_lem_4470 (n : ℕ) (a b : ℝ) (m : ℕ) (μ : ℝ) :
    AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0)) m μ ≤ 1 := by
  simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
  split_ifs
  · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
  · simp

theorem exp_eq_lem_14 (g : CoreArithmeticNs2422) (n : ℕ) :
    g.CoreArithmeticNs2604 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0))) := by
  have hη := g.val_fld_6058
  have key : ∀ i < g.K, ∀ ν ∈ g.absDef_114 i,
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ≥0)) ν = 1 := by
    intro i hi ν hν
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hν
    apply Set.indicator_of_mem
    have h_step_hyp_53404 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (by positivity))) hν.1
    · exact hν.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_hyp_53404 hη.le)) g.val_fld_5168.le)
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · rw [key i hi μ hμ, key i hi μ' hμ']
    · rfl
  · simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · rw [← exp_sum_mem_lem_16 g g.K μ]
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi)) _
    · rfl

end ArtinDedekindLSeries.Filter.CoreArithmeticNs1028
