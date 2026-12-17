import Proofs.NumberField.NumberFieldMatrixDetNeZero9
import Proofs.Matrix.MatrixTraceFinrank13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix35
import Proofs.NumberField.NumberFieldFinrank18
import Proofs.General.AuxLemmas1497
import Proofs.Matrix.MatrixDetTrace59
import Proofs.Matrix.MatrixTraceFinrank18
import Proofs.Matrix.MatrixCard
import Proofs.Matrix.MatrixComplexExp15
import Proofs.General.AuxDefs61
set_option autoImplicit false
noncomputable section
namespace AuxNs893.L
open aux_sym_9078 aux_sym_2832 aux_sym_2832.aux_sym_2594
theorem aux_lem_20670 (h : aux_sym_1782) : aux_sym_7288.matrixSubmoduleCardDef_3 := I.aux_lem_15198 h.h0 h.h1 aux_sym_6397.aux_lem_22874 I.aux_sym_4960 h.nz
theorem aux_lem_15059 (x : Ext) (h : aux_sym_1782) : numberFieldFinrankDef_103 :=
  have aux_sym_10778 := AuxNs5745.aux_lem_3125 aux_sym_6390.aux_lem_22248
  aux_lem_15853 x h.h0 h.h1 (aux_sym_6397.aux_sym_5980 x h.h0 h.h1 h.aux_sym_10871) (AuxNs6270.aux_lem_25411 h.h0) (aux_sym_6397.aux_lem_29979 h.nz x h.h0 h.h1 h.aux_sym_10871 (aux_sym_6662.aux_lem_4700 x.fr.aux_sym_9303))
    (AuxNs5557.aux_sym_9058 aux_sym_10778) (aux_sym_642 x) (aux_sym_1047 x) (aux_lem_14898 aux_sym_6390.aux_lem_22248 x.aux_sym_2765.1 x.aux_sym_2765.2.1) (aux_lem_5678 x h.h0 h.h1 (aux_lem_20670 h) h.aux_sym_10871 aux_lem_17704 h.pt
      (aux_lem_27819 (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067)) (aux_sym_5032 h.h0 h.h1 (aux_lem_20670 h) h.aux_sym_6544 h.nz h.aux_sym_2364 (aux_lem_20106 h.h1 h.p1 h.aux_sym_1323) h.aux_sym_4257)
      (aux_lem_13181 x.fr aux_sym_3620.aux_lem_7167) (aux_lem_7651 x) (AuxNs4767.aux_sym_5208 x.fr.aux_sym_2854 aux_sym_10778))
theorem aux_lem_17128 (go : auxDef_9242) {g M : ℕ} (l : AuxNs34 6 g M) : aux_sym_2152 g M (aux_sym_3620.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.aux_sym_148 (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem aux_lem_10976 (x : Ext) (h : aux_sym_1782) (go : auxDef_9242) : numberFieldFinrankDef_91 := by
  intro g M l r R aux_sym_8806 T k _ y hy
  obtain ⟨c, b, lc⟩ := aux_lem_15059 x h g M _ (aux_lem_17128 go (l.mono (by norm_num) le_rfl)) r R aux_sym_8806.1 ((Nat.le_add_left r g).trans aux_sym_8806.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (aux_sym_3620.up b))⟩
  have : 0 ≤ aux_sym_7288.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem aux_lem_27587 (x : Ext) (h : aux_sym_1782) (go : auxDef_9242) {g M : ℕ} (l : AuxNs34 6 g M) : aux_sym_7288.numberFieldFinrankDef_75 g M := fun r =>
  (aux_lem_15059 x h g M _ (aux_lem_17128 go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end AuxNs893.L
