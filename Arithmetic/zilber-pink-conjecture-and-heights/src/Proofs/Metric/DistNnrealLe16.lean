module

public import Proofs.Measure.MeasurableMeasureZmod55
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_lem_181 (z z' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 z) (v.aux_sym_344 z') ≤ dist z z' :=
  (v.dist_nnreal_eq_zero_lem z z').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 z z')

theorem aux_eq_zero_lem_252 (n : v.T.toAuxStruct262.X) : v.b (0 : aux_sym_6440 𝔏) n = 0 := by
  have h := v.dist_le_lem_175 0 n
  have hn : aux_sym_2804 (0 : aux_sym_6440 𝔏).aux_sym_2728 = 0 :=
    le_antisymm ((aux_sym_6440.aux_le_lem_2853 v.aux_sym_1852 0).trans (by simp)) (by unfold aux_sym_10020.aux_sym_2804; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end aux_sym_9833
