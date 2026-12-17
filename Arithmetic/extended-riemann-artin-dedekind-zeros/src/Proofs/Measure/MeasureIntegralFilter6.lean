module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurableMeasureIntegrable70
public import Proofs.Finset.ExpLogNnreal8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureIntegralNs7

open aux_sym_9833 aux_sym_9833.AuxNs589

abbrev nnrealFinsetIndicatorDef_7 (g : aux_sym_6503) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_9833.Cone.auxDef_5939 n fun μ => ∑ i ∈ Finset.range g.K, (g.aux_sym_2084 i).indicator 1 μ

theorem nnreal_finset_eq_lem_5 (g : aux_sym_6503) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = finsetIndicatorSumDef_3 g (fun _ => 1) μ := by
  unfold finsetIndicatorSumDef_3
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nnreal_indicator_eq_lem, one_mul]

theorem aux_eq_lem_8682 (g : aux_sym_6503) (μ : ℝ) :
    finsetIndicatorSumDef_3 g (fun _ => 1) μ * finsetIndicatorSumDef_3 g (fun _ => 1) μ = finsetIndicatorSumDef_3 g (fun _ => 1) μ := by
  unfold finsetIndicatorSumDef_3
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.aux_sym_2084 i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.aux_sym_2084 i := Set.disjoint_left.1 (aux_lem_23971 g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.aux_sym_2084 i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem aux_eq_lem_5903 (g : aux_sym_6503) (n : ℕ) :
    integralNnrealFinsetDef n (nnrealFinsetIndicatorDef_7 g n) (nnrealFinsetIndicatorDef_7 g n) = n * (g.K * g.η) := by
  unfold integralNnrealFinsetDef
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((nnrealFinsetIndicatorDef_7 g n m μ : ℝ≥0) : ℝ) * nnrealFinsetIndicatorDef_7 g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((nnrealFinsetIndicatorDef_7 g n m μ : ℝ≥0) : ℝ) * nnrealFinsetIndicatorDef_7 g n m μ / μ) =
        fun μ => finsetIndicatorSumDef_3 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [nnrealFinsetIndicatorDef_7, aux_sym_9833.Cone.auxDef_5939, if_pos hm']
      rw [nnreal_finset_eq_lem_5, aux_eq_lem_8682]
    rw [e, integral_finset_eq_lem_7]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem aux_eq_lem_10914 (g : aux_sym_6503) (n : ℕ) : integralNnrealFinsetDef_3 n (nnrealFinsetIndicatorDef_7 g n) = n * (g.K * g.η) := by
  unfold integralNnrealFinsetDef_3
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((nnrealFinsetIndicatorDef_7 g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((nnrealFinsetIndicatorDef_7 g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => finsetIndicatorSumDef_3 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [nnrealFinsetIndicatorDef_7, aux_sym_9833.Cone.auxDef_5939, if_pos hm']
      rw [nnreal_finset_eq_lem_5]
    rw [e, integral_finset_eq_lem_7]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def auxDef_4661 (g : aux_sym_6503) (n : ℕ) : AuxStruct14 g g.K where
  aux_sym_8806 := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem aux_le_lem_231 (g : aux_sym_6503) (n : ℕ) : (auxDef_4661 g n).n ≤ n := by
  unfold AuxStruct14.n auxDef_4661
  try dsimp only
  split_ifs <;> omega

theorem aux_eq_lem_13951 (g : aux_sym_6503) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((auxDef_4661 g n).trunc (auxDef_4661 g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem aux_eq_lem_2175 (g : aux_sym_6503) (n : ℕ) :
    ((auxDef_4661 g n).trunc (auxDef_4661 g n).n).aux_sym_3831 = nnrealFinsetIndicatorDef_7 g n := by
  funext m μ
  rw [show ((auxDef_4661 g n).trunc (auxDef_4661 g n).n).aux_sym_3831 m μ = ∑ i ∈ Finset.range g.K,
      if m < ((auxDef_4661 g n).trunc (auxDef_4661 g n).n).f i then 1 * (g.aux_sym_2084 i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [nnrealFinsetIndicatorDef_7, aux_sym_9833.Cone.auxDef_5939, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aux_eq_lem_13951 g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [nnrealFinsetIndicatorDef_7, aux_sym_9833.Cone.auxDef_5939, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [aux_eq_lem_13951 g n (Finset.mem_range.1 hi), if_neg hmn]

end aux_sym_10207.Filter.MeasureIntegralNs7
