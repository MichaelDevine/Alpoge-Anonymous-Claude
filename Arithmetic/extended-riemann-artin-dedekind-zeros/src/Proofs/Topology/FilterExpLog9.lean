module

public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1883

open aux_sym_9833

def logDef_70 (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) : aux_sym_6503 where
  β := β
  η := Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊
  K := ⌊T⌋₊
  fld_2271 := hβ
  fld_2681 := by
    have aux_sym_4786 : 0 < T := by linarith
    have hfl : (0 : ℝ) < ⌊T⌋₊ := by
      have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    refine div_pos (Real.log_pos ?_) hfl
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ aux_sym_4786]; linarith
    linarith
  fld_1681 := by
    have aux_sym_4786 : 0 < T := by linarith
    have hfl : (100 : ℝ) ≤ ⌊T⌋₊ := by
      have : (100 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have h4 : 0 ≤ 2 / T := by positivity
    have hx : 0 < 2 * (1 - 2 / T) := by
      have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ aux_sym_4786]; linarith
      linarith
    have hl := Real.log_le_sub_one_of_pos hx
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem exp_eq_lem_108 (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) :
    Real.exp ((logDef_70 β T hβ hT).K * (logDef_70 β T hβ hT).η) = 2 * (1 - 2 / T) := by
  have aux_sym_4786 : 0 < T := by linarith
  have hfl : (0 : ℝ) < ⌊T⌋₊ := by
    have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hx : 0 < 2 * (1 - 2 / T) := by
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ aux_sym_4786]; linarith
    linarith
  show Real.exp ((⌊T⌋₊ : ℝ) * (Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊)) = _
  rw [mul_div_cancel₀ _ hfl.ne', Real.exp_log hx]

theorem exp_nnreal_mem_lem_2 (g : aux_sym_6503) (n : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range n, (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc g.β (g.β * Real.exp (n * g.η))).indicator (fun _ => (1 : ℝ≥0)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hη := g.fld_2681
    have hb : g.β ≤ g.β * Real.exp (n * g.η) :=
      le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (by positivity))
    have hc : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp (((n : ℝ) + 1) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le))
        g.fld_2271.le
    have hd : Disjoint (Set.Ioc g.β (g.β * Real.exp (n * g.η)))
        (Set.Ioc (g.β * Real.exp (n * g.η)) (g.β * Real.exp (((n : ℝ) + 1) * g.η))) :=
      Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    push_cast
    rw [← Set.Ioc_union_Ioc_eq_Ioc hb hc, Set.indicator_union_of_disjoint hd]
    rfl

theorem exp_nnreal_mem_lem (g : aux_sym_6503) :
    (fun μ => ∑ j ∈ Finset.range g.K, (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ≥0) μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0) :=
  funext fun μ => exp_nnreal_mem_lem_2 g g.K μ

theorem nnreal_indicator_lem_2 (n : ℕ) (a b : ℝ) :
    AuxNs5949 n (aux_sym_9833.Cone.auxDef_5939 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
    · simp
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le _ | (exfalso; omega) | simp
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    rw [if_neg (by omega)]

theorem nnreal_indicator_le_lem_3 (n : ℕ) (a b : ℝ) (m : ℕ) (μ : ℝ) :
    aux_sym_9833.Cone.auxDef_5939 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0)) m μ ≤ 1 := by
  simp only [aux_sym_9833.Cone.auxDef_5939]
  split_ifs
  · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
  · simp

theorem exp_nnreal_lem (g : aux_sym_6503) (n : ℕ) :
    g.AuxNs4445 (aux_sym_9833.Cone.auxDef_5939 n ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0))) := by
  have hη := g.fld_2681
  have key : ∀ i < g.K, ∀ ν ∈ g.aux_sym_2084 i,
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ≥0)) ν = 1 := by
    intro i hi ν hν
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hν
    apply Set.indicator_of_mem
    have h_step_47289 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (by positivity))) hν.1
    · exact hν.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_47289 hη.le)) g.fld_2271.le)
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · rw [key i hi μ hμ, key i hi μ' hμ']
    · rfl
  · simp only [aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · rw [← exp_nnreal_mem_lem_2 g g.K μ]
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi)) _
    · rfl

end aux_sym_10207.Filter.AuxNs1883
