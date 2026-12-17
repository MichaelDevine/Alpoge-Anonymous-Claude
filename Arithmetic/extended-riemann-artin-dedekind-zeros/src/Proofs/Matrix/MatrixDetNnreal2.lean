module

public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Measure.MeasurePolyMatrixNeZero2
public import Proofs.Measure.MeasureFilterDist34

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.AuxNs6437

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_matrix_det_lem_44 {A : aux_sym_279} {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : auxDef_4947) (p : ℚ × ℚ) :
    g • ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (x v)) R fun v => aux_sym_10033.aux_lem_6400 R _).aux_sym_228.aux_sym_347 p).aux_sym_2728 =
      ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (g • x v)) R fun v => aux_sym_10033.aux_lem_6400 R _).aux_sym_228.aux_sym_347 p).aux_sym_2728 := by
  have hz : ∀ v, (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (g • x v)) R fun v => aux_sym_10033.aux_lem_6400 R _).z v =
      aux_sym_3844.aux_decl_926 (A.act.hom g) (A.fld_1840 g Unit)
        ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (x v)) R fun v => aux_sym_10033.aux_lem_6400 R _).z v) := fun v => by
    show aux_sym_10033.aux_decl_664 R (g • x v) = aux_sym_3844.aux_decl_926 (A.act.hom g) (A.fld_1840 g Unit) (aux_sym_10033.aux_decl_664 R (x v))
    rw [AuxStruct53.aux_eq_lem_22]
    exact (AuxNs1811.aux_eq_lem_7620 (A.act.hom g) (A.fld_1840 g Unit) R (x v)).symm
  rw [aux_sym_10033.aux_eq_lem_1171 (A.act.hom g) (A.fld_1840 g Unit)
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (x v)) R fun v => aux_sym_10033.aux_lem_6400 R _)
    (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => aux_sym_10033.aux_decl_664 R (g • x v)) R fun v => aux_sym_10033.aux_lem_6400 R _) rfl hz p,
    AuxStruct53.aux_eq_lem_22, ← AuxNs549.aux_sym_5875]
  rfl

end aux_sym_10207.AuxNs207.AuxNs6437
