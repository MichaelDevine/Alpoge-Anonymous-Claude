module
public import Proofs.Topology.DetPrimeTendstoNeZero2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3021
open aux_sym_10020 aux_sym_10033

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] {α : Type*} {l : Filter α}

theorem aux_eq_lem_13820 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_nhds_of_nnreal_lem_4 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [aux_sym_9889, dist_nnreal_fld])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem tendsto_nhds_lem_123 [AuxNs355 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendsto_nhds_of_nnreal_lem_4 tendsto_const_nhds
    (AuxNs355.tendsto_nhds_of_filter_lem_2 hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem tendsto_nhds_of_prime_lem (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_lem p)

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_12947 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    AuxNs2652 (d.aux_sym_4638 z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [aux_sym_3844.AuxStruct334.aux_sym_1662]
  · exact congrArg _ (h1 a)
  · rw [h2, d.aux_sym_6579]
  · rw [h3, d.aux_eq_lem_2362]

end aux_sym_4249.aux_sym_1256.AuxNs3021
