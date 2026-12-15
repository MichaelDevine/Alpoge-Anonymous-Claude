import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticStruct68
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088Part2

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville Arithmetic2.E

variable {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ}

theorem core_arithmetic_eq_lem_13522 (h : CoreArithmeticNs2322.MatrixLinearNs104 T s m) : ExplicitBounds.CoreArithmeticNs1428.CoreArithmeticNs400 T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.core_arithmetic_mem_lem_184⟩

def coreArithmeticDef_514 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : ExplicitBounds.CoreArithmeticNs1428.CoreArithmeticNs910 T s m dp w ε) : CoreArithmeticNs2322.CoreArithmeticNs940 T s m dp w ε where
  𝔏 := L.carrier
  rk := L.val_fld_4882
  val := L.value
  Ψ := L.slope
  io := L.val_fld_2466
  primeDef_258 := L.val_fld_788
  prop_fld_1432 := L.prop_fld_632
  convex_measure_le_lem_498 := L.prop_fld_1852
  convex_measure_le_lem_3112 := L.prop_fld_1004
  convex_measure_le_lem_1374 := L.prop_fld_1840
  convex_measure_le_lem_662 := L.prop_fld_924
  top := L.artin_galois_le_lem_590
  matrix_linear_le_of_matrix_lem_70 := L.prop_fld_1362
  matrix_linear_eq_zero_lem_1696 := L.prop_fld_1258
  con := L.prop_fld_1380
  convex_measure_eq_lem_632 := L.liouville

def coreArithmeticDef_1872 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : CoreArithmeticNs2322.CoreArithmeticNs940 T s m dp w ε) : ExplicitBounds.CoreArithmeticNs1428.CoreArithmeticNs910 T s m dp w ε where
  carrier := L.𝔏
  val_fld_4882 := L.rk
  value := L.val
  slope := L.Ψ
  val_fld_2466 := L.io
  val_fld_788 := L.primeDef_258
  prop_fld_632 := L.prop_fld_1432
  prop_fld_1852 := L.convex_measure_le_lem_498
  prop_fld_1004 := L.convex_measure_le_lem_3112
  prop_fld_1840 := L.convex_measure_le_lem_1374
  prop_fld_924 := L.convex_measure_le_lem_662
  artin_galois_le_lem_590 := L.top
  prop_fld_1362 := L.matrix_linear_le_of_matrix_lem_70
  prop_fld_1258 := L.matrix_linear_eq_zero_lem_1696
  prop_fld_1380 := L.con
  liouville := L.convex_measure_eq_lem_632

end Arithmetic2.EffectiveAbcEngine
