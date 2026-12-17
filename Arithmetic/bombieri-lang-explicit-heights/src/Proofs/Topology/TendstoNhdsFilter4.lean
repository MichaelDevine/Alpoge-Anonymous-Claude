module

public import Proofs.Measure.MeasureMatrixTendsto5

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Ξ x y z : M.F}

theorem aux_sym_7087.aux_sym_169 (Ξ x : M.F) : aux_sym_7087 Ξ x x := aux_sym_10229 (t := 0) rfl
theorem aux_sym_7087.symm (h : aux_sym_7087 Ξ x y) : aux_sym_7087 Ξ y x := (aux_eq_lem_4090 Ξ y x).trans h
theorem aux_sym_7087.trans (h : aux_sym_7087 Ξ x y) (h' : aux_sym_7087 Ξ y z) : aux_sym_7087 Ξ x z :=
  le_antisymm ((aux_le_lem_4739 Ξ x y z).trans (by rw [h, h', add_zero])) (aux_le_lem_8617 Ξ x z)
theorem aux_sym_7087.smul (h : aux_sym_7087 Ξ x y) (c : ℝ≥0) : aux_sym_7087 Ξ (c • x) (c • y) := by rw [aux_sym_7087, eq_of_nnreal_lem_303, h, mul_zero]
theorem tendsto_nhds_iff_lem_2 :
    aux_sym_7087 Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_nhds_lem_101 Ξ x y, tendsto_nhds_unique (tendsto_nhds_lem_101 Ξ x y)⟩
theorem aux_sym_7087.aux_eq_lem_4816 (h : aux_sym_7087 Ξ x y) (z : M.F) : distNnrealIInfDef Ξ x z = distNnrealIInfDef Ξ y z :=
  le_antisymm ((aux_le_lem_4739 Ξ x y z).trans (by rw [h, zero_add]))
    ((aux_le_lem_4739 Ξ y x z).trans (by rw [h.symm, zero_add]))

end aux_sym_4249.aux_sym_1256
