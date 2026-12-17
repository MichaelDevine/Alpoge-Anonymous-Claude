module

public import Proofs.Topology.FilterContinuousDistMem
public import Proofs.Measure.MeasureFilterDistLe4

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem le_of_nnreal_lem_60 {K : Set X} (h : AuxNs2133 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    aux_sym_6129 z (proj K z) = aux_sym_2804 (proj K z) ^ 2 ∧ ∀ u ∈ K, aux_sym_6129 z u ≤ aux_sym_6129 (proj K z) u := by
  have key : ∀ u ∈ K, aux_sym_2804 (proj K z) ^ 2 + aux_sym_6129 z u ≤ aux_sym_6129 z (proj K z) + aux_sym_6129 (proj K z) u := fun u hu => by
    have := (aux_lem_5750 h z).2 u hu
    simp only [dist_lem] at this
    linarith
  have h₀ := key _ (hs 0 _ (aux_sym_5184 h z))
  have h₂ := key _ (hs 2 _ (aux_sym_5184 h z))
  simp only [eq_of_nnreal_lem_359, aux_sym_2604, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [AuxNs355 X] in
theorem dist_sum_mem_of_finset_lem_2 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      aux_sym_2804 u ^ 2 + ∑ i ∈ s, w i * aux_sym_2804 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * aux_sym_6129 (x i) u := by
  rw [← one_mul (aux_sym_2804 u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_lem, aux_sym_876]; ring

theorem sum_le_of_finset_lem_20 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * aux_sym_6129 (x i) u ≤ aux_sym_6129 (finsetDef_384 s w x) u) ∧
      ∑ i ∈ s, w i * aux_sym_6129 (x i) (finsetDef_384 s w x) = aux_sym_2804 (finsetDef_384 s w x) ^ 2 := by
  have key : ∀ u, aux_sym_2804 (finsetDef_384 s w x) ^ 2 + ∑ i ∈ s, w i * aux_sym_6129 (x i) u ≤
      ∑ i ∈ s, w i * aux_sym_6129 (x i) (finsetDef_384 s w x) + aux_sym_6129 (finsetDef_384 s w x) u := fun u => by
    have := dist_sum_le_lem_30 s w x h0 h1 u
    rw [dist_sum_mem_of_finset_lem_2 s w x h1, dist_sum_mem_of_finset_lem_2 s w x h1, dist_lem, aux_sym_876 u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * aux_sym_6129 (x i) (a • finsetDef_384 s w x) = a * ∑ i ∈ s, w i * aux_sym_6129 (x i) (finsetDef_384 s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [eq_of_nnreal_lem_359]; ring
  have h₀ := key ((0 : ℝ≥0) • finsetDef_384 s w x)
  have h₂ := key ((2 : ℝ≥0) • finsetDef_384 s w x)
  rw [hsum, eq_of_nnreal_lem_359, aux_sym_2604] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem aux_eq_lem_14291 (x n : X) : aux_sym_5047 (fun t : ℝ≥0 => t • x) n = aux_sym_6129 x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => aux_sym_6129 x n - aux_sym_2804 n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (aux_sym_6129 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_lem, zero_smul', aux_eq_zero_lem_2150, aux_eq_zero_lem_1076, eq_of_nnreal_lem_359, aux_sym_876 n x]
  field_simp
  ring

end aux_sym_4249.aux_sym_10020.AuxNs3948
