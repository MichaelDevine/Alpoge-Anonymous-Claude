module

public import Proofs.Topology.DetPrimeTendstoNeZero

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3021
open aux_sym_10020 aux_sym_10033

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] {α : Type*} {l : Filter α}

theorem aux_eq_lem_13820 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_nhds_of_nnreal_lem_4 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (aux_sym_10020.continuous_lem_7.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_nhds_lem_123 [AuxNs355 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuous_lem_69.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_nhds_of_prime_lem (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_lem p)

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_12947 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    AuxNs2652 (d.aux_sym_4638 z) R :=
  ⟨fun a => congrArg (d.aux_sym_8744 Unit) (h.1 a), (congrArg (d.aux_sym_8744 Unit) h.2.1).trans (d.aux_sym_6579 Unit),
    (congrArg (d.aux_sym_8744 Unit) h.2.2).trans (aux_sym_6440.aux_eq_lem_5399 _ (d.aux_sym_6370 Unit))⟩

end aux_sym_4249.aux_sym_1256.AuxNs3021
