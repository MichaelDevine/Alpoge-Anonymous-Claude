module

public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Measure.MeasureFilterDistLe18

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem le_of_nnreal_lem_60 {K : Set X} (h : AuxNs2133 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    aux_sym_6129 z (proj K z) = aux_sym_2804 (proj K z) ^ 2 ∧ ∀ u ∈ K, aux_sym_6129 z u ≤ aux_sym_6129 (proj K z) u := by
  obtain ⟨hp, aux_sym_6589⟩ := aux_lem_5750 h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [aux_sym_10020.zero_smul'] using hs 0 p hp
  have a0 := aux_sym_6589 0 h0
  have a2 := aux_sym_6589 _ (hs 2 p hp)
  rw [dist_lem z p, dist_lem p 0, dist_lem z 0] at a0
  simp only [aux_eq_zero_lem_2150, aux_eq_zero_lem_235] at a0
  rw [dist_lem z p, dist_lem p, dist_lem z, aux_eq_lem_14871, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359,
    aux_sym_2604] at a2
  push_cast at a2
  have e : aux_sym_6129 z p = aux_sym_2804 p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := aux_sym_6589 u hu
  rw [dist_lem z p, dist_lem p u, dist_lem z u, e] at a
  linarith

omit [AuxNs355 X] in
theorem dist_sum_mem_of_finset_lem_2 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      aux_sym_2804 u ^ 2 + ∑ i ∈ s, w i * aux_sym_2804 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * aux_sym_6129 (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * aux_sym_2804 u ^ 2 + w i * aux_sym_2804 (x i) ^ 2 - 2 * (w i * aux_sym_6129 (x i) u) := fun i _ => by
    rw [dist_lem, aux_sym_876]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem sum_le_of_finset_lem_20 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * aux_sym_6129 (x i) u ≤ aux_sym_6129 (finsetDef_384 s w x) u) ∧
      ∑ i ∈ s, w i * aux_sym_6129 (x i) (finsetDef_384 s w x) = aux_sym_2804 (finsetDef_384 s w x) ^ 2 := by
  set b := finsetDef_384 s w x
  have aux_sym_6589 := fun z => dist_sum_le_lem_30 s w x h0 h1 z
  simp only [dist_sum_mem_of_finset_lem_2 s w x h1] at aux_sym_6589
  have a0 := aux_sym_6589 0
  have a2 := aux_sym_6589 ((2 : ℝ≥0) • b)
  simp only [aux_eq_zero_lem_235, mul_zero, Finset.sum_const_zero, aux_eq_zero_lem_2150] at a0
  have e2 : ∑ i ∈ s, w i * aux_sym_6129 (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * aux_sym_6129 (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq_of_nnreal_lem_359]; push_cast; ring
  rw [e2, dist_lem, aux_eq_lem_14871, aux_sym_1725, aux_sym_2604] at a2
  rw [dist_lem, aux_eq_zero_lem_2150, aux_eq_zero_lem_1076] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * aux_sym_6129 (x i) b = aux_sym_2804 b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := aux_sym_6589 u
  rw [e, dist_lem, aux_sym_876 u b] at a
  linarith

theorem aux_eq_lem_14291 (x n : X) : aux_sym_5047 (fun t : ℝ≥0 => t • x) n = aux_sym_6129 x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => aux_sym_6129 x n - aux_sym_2804 n ^ 2 / (2 * t)) atTop (𝓝 (aux_sym_6129 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [aux_sym_10020.zero_smul']
  rw [dist_lem n, dist_comm, ← aux_sym_2804, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 n x]
  field_simp
  ring

end aux_sym_4249.aux_sym_10020.AuxNs3948
