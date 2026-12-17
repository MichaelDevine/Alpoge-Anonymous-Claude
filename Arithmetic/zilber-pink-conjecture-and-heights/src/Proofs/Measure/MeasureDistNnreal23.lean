module
public import Proofs.Measure.MeasureDistNnreal21
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Topology.EventuallyFilterDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

theorem IsRat.aux_sym_7795 {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [aux_sym_6440.aux_sym_1080, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.aux_sym_2338 ξ 0 y
  rw [aux_sym_6440.aux_eq_lem_6083] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem aux_lem_32095 {z : A.M.F} {R' : ℝ} (h : auxDef_4865 z 1 R') : aux_sym_10033.AuxNs2652 z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem dist_le_lem_293 (hA : d.aux_decl_646 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.AuxNs1526 z ∧ aux_sym_10033.AuxNs2652 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.aux_sym_181| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_step_17229 : (0 : ℝ) ≤ l := by linarith
  have hy' := aux_sym_9833.IsRat.aux_sym_7795 hy l.toNNReal
  rw [Real.coe_toNNReal _ h_step_17229] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_step_47938, -⟩ := dist_le_lem_76 hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, aux_lem_32095 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_step_17229 (aux_sym_4249.aux_sym_1256.AuxNs57.IsRat.aux_le_lem_620 hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end aux_sym_9833
